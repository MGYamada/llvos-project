#include "LLVOSABI.h"
#include "Memory.hpp"
#include <algorithm>
#include <cinttypes>
#include <cstdio>
#include <limits>
#include <numeric>

namespace llvos {

namespace {
constexpr Word local = LLVOS_ROUTE_LOCALVIEW, shared = LLVOS_ROUTE_SHARED,
               rma = LLVOS_ROUTE_RMA, messages = LLVOS_ROUTE_MESSAGES;
constexpr Word read = LLVOS_ACCESS_READ, write = LLVOS_ACCESS_WRITE, add = LLVOS_ACCESS_ADD;
constexpr Word chunk = 65536;
constexpr int transferTag = 1, contributionTag = 2, haloTag = 3;
constexpr const char *routes[] = {"local", "shared", "rma", "messages"};

MPI_Aint bytes(Word count) {
    require(count <= std::numeric_limits<MPI_Aint>::max() / sizeof(Word), "arena is too large");
    return static_cast<MPI_Aint>(count * sizeof(Word));
}
// Charge a fixed loop cost per word and bound the number of span calls.
// Inline execution keeps the same future and loan until the explicit wait.
std::future<Word> schedule(Runtime &rt, Word words, Word spans, Word instructions,
                           std::packaged_task<Word()> job) {
    if (!inlineRange(words, spans, instructions, !rt.pending.empty()))
        return rt.pool.submit(std::move(job));
    auto done = job.get_future();
    job();
    return done;
}
} // namespace

void Memory::sync(const Arena &arena, std::optional<Word> resource) {
    if (arena.shared == MPI_WIN_NULL) return;
    // Publish stores before the shared-domain rendezvous, then acquire peers'
    // stores. An interprocess barrier alone does not synchronize window copies.
    mpi(MPI_Win_sync(arena.shared));
    if (resource) trace.event("sync", step, *resource);
    mpi(MPI_Barrier(world.shared));
    if (resource && trace) trace.event("barrier", step, *resource, world.sharedRanks.begin()->first);
    mpi(MPI_Win_sync(arena.shared));
    if (resource) trace.event("sync", step, *resource);
    life.event("domain-sync", step, resource.value_or(arena.region), arena.region);
}

void Memory::allocate(Word id, bool useShared, Word count) {
    auto [it, ok] = arenas.try_emplace(id);
    require(ok, "duplicate allocation");
    Arena &a = it->second;
    a.region = id;
    a.size = count;
    life.event("arena", step, id, count, useShared);
    if (useShared) {
        require(world.shared != MPI_COMM_NULL, "shared memory domain is unavailable");
        mpi(MPI_Win_allocate_shared(bytes(count), sizeof(Word), MPI_INFO_NULL,
                                    world.shared, &a.base, &a.shared));
        life.event("map-open", step, id, bytes(count), sizeof(Word));
        int *model = nullptr, flag = 0;
        mpi(MPI_Win_get_attr(a.shared, MPI_WIN_MODEL, &model, &flag));
        require(flag && *model == MPI_WIN_UNIFIED, "shared mapping requires the unified memory model");
        mpi(MPI_Win_lock_all(0, a.shared));
        life.event("lock", step, id);
        if (count) std::fill_n(a.base, count, Word{0});
        sync(a);
    } else {
        a.storage.resize(count);
        a.base = a.storage.data();
    }
    if (world.trace)
        std::fprintf(stderr, "LLVOS rank=%d arena=%" PRIu64 " elements=%" PRIu64 "\n",
                     world.rank, id, count);
}

void Memory::launch(Word id, const Word *d, RangeWorker range, Word cost) {
    auto &a = arenas.at(d[2]);
    require(d[3] <= 2, "invalid launch argument mode");
    const bool indexed = d[3] != 0;
    const Word scalar = d[3] == 2 ? d[4] : d[3];
    const Word value = d[4], expected = d[5];
    struct Span { Word offset, count, index; };
    std::vector<Span> spans;
    Word localCount = 0;
    for (Word i = 0; i < d[6]; ++i) {
        const auto row = d + 7 + 3 * i;
        require(row[0] <= a.size && row[1] <= a.size - row[0], "task span outside arena");
        require(row[1] && row[1] <= a.size - localCount, "invalid task coverage");
        localCount += row[1];
        spans.push_back({row[0], row[1], row[2]});
    }
    auto task = schedule(rt, localCount, d[6], cost, std::packaged_task<Word()>(
        [base = a.base, range, indexed, value, scalar, spans = std::move(spans)] {
            Word completed = 0;
            for (const auto &s : spans) {
                range(base + s.offset, nullptr, s.count, indexed ? s.index : value, scalar, nullptr, 0);
                completed += s.count;
            }
            return completed;
        }));
    require(tasks.emplace(id, Task{std::move(task), &a, expected}).second, "duplicate task");
    life.event("task", step, id, a.region);
}

// Read tickets immediately precede the write ticket and remain live
// until wait. Only the halo source participates in communication.
void Memory::stencil(Word id, const Word *d, EdgeWorker worker, RangeWorker range,
                     Word cost, Word reads, bool hasHalo, Word uniform) {
    const auto &src = arenas.at(d[2]);
    auto &dst = arenas.at(d[3]);
    require(id && stencilReads.at(id - 1) == &src, "missing stencil read loan");
    require(&src != &dst && src.size == dst.size, "invalid stencil arenas");
    std::vector<const Word *> inputs;
    for (Word i = hasHalo ? 1 : 0; i < reads; ++i) {
        const Arena *a = stencilReads.at(id - 1 - i);
        require(a != &dst && a->size == dst.size, "invalid local input");
        inputs.push_back(a->base);
    }
    const Word total = d[4];
    struct Span { Word base, count, first, left, right; };
    struct Edge { Word boundary; int peer; Word send; Word *receive; };
    std::vector<Span> spans(d[5]);
    std::vector<Edge> edges;

    // Each peer pair visits common boundaries in increasing global order.
    // Left precedes right even for one-word spans, so one tag suffices for
    // irregular placements where the same ranks alternate several times.
    auto halo = [&](Word boundary, Word peer, Word index, Word localIndex, Word &value) {
        if (boundary == 0 || boundary == total) {
            require(peer == UINT64_MAX, "unexpected stencil neighbor");
            value = 0;
        } else if (peer == static_cast<Word>(world.rank)) {
            require(index < src.size, "stencil neighbor outside arena");
            value = src.base[index];
        } else {
            require(peer < static_cast<Word>(world.size), "invalid stencil peer");
            edges.push_back({boundary, static_cast<int>(peer), src.base[localIndex], &value});
        }
    };
    Word packed = 0, stop = 0;
    for (Word i = 0; i < d[5]; ++i) {
        const auto row = d + 6 + 7 * i;
        auto &s = spans[i];
        s.base = row[0];
        s.count = row[1];
        const Word first = row[2];
        require(s.base == packed && s.count && s.count <= src.size - packed &&
                first >= stop && first < total && s.count <= total - first,
                "invalid stencil span");
        packed += s.count;
        stop = first + s.count;
        s.first = first;
        if (hasHalo) {
            halo(first, row[3], row[4], s.base, s.left);
            halo(stop, row[5], row[6], packed - 1, s.right);
        }
    }
    require(packed == src.size, "incomplete stencil coverage");
    require(edges.size() <= std::numeric_limits<int>::max() / 2, "too many stencil requests");
    if (!edges.empty()) {
        std::vector<MPI_Request> requests(2 * edges.size());
        auto next = requests.data();
        for (auto &e : edges)
            mpi(MPI_Irecv(e.receive, 1, MPI_UINT64_T, e.peer, haloTag, MPI_COMM_WORLD, next++));
        for (auto &e : edges)
            mpi(MPI_Isend(&e.send, 1, MPI_UINT64_T, e.peer, haloTag, MPI_COMM_WORLD, next++));
        mpi(MPI_Waitall(static_cast<int>(requests.size()), requests.data(), MPI_STATUSES_IGNORE));
        if (world.trace)
            for (const auto &e : edges)
                std::fprintf(stderr, "LLVOS rank=%d stencil=%" PRIu64 " boundary=%" PRIu64
                             " send=%d recv=%d\n", world.rank, id, e.boundary, e.peer, e.peer);
    }

    auto task = schedule(rt, packed, d[5], cost, std::packaged_task<Word()>(
        [in = src.base, out = dst.base, worker, range, uniform, hasHalo,
         inputs = std::move(inputs), spans = std::move(spans)] {
            Word completed = 0;
            for (const auto &s : spans) {
                const Word *x = in + s.base;
                Word *y = out + s.base;
                if (!hasHalo) {
                    range(y, nullptr, s.count, s.first, uniform, inputs.data(), s.base);
                } else {
                    worker(y, s.left, s.count == 1 ? s.right : x[1], s.first,
                           uniform, inputs.data(), s.base);
                    if (s.count > 2)
                        range(y + 1, x + 1, s.count - 2, s.first + 1,
                              uniform, inputs.data(), s.base + 1);
                    if (s.count > 1) {
                        const Word last = s.count - 1;
                        worker(y + last, x[last - 1], s.right, s.first + last,
                               uniform, inputs.data(), s.base + last);
                    }
                }
                completed += s.count;
            }
            return completed;
        }));
    require(tasks.emplace(id, Task{std::move(task), &dst, total}).second, "duplicate task");
    life.task(step, id, dst.region, reads);
}

void Memory::await(Word id) {
    auto &task = tasks.at(id);
    life.event("task-wait", step, id);
    const Word count = rt.complete(task.done, step);
    Word total;
    mpi(MPI_Allreduce(&count, &total, 1, MPI_UINT64_T, MPI_SUM, MPI_COMM_WORLD));
    require(total == task.expected, "task coverage mismatch");
    sync(*task.arena);
    tasks.erase(id);
    life.event("task-done", step, id, count, total);
}

// Rows are in logical order but offsets are relative to packed local
// arenas. Intersect before exposing an RMA window or starting any transfer.
void Memory::clipRead(std::vector<Word> &d, const Control::ReadRange &range) {
    require(d.size() >= 9 && d[1] == range.slot && d[4] == read && d[6] == 1 &&
            d.size() == 9 + 4 * d[7], "invalid dynamic read descriptor");
    Word skip = range.offset, left = range.count;
    size_t next = 9;
    for (size_t i = 9; i < d.size() && left; i += 4) {
        const Word length = d[i+2];
        if (skip >= length) {
            skip -= length;
            continue;
        }
        const Word take = std::min(left, length - skip);
        const Word backend = d[i+3];
        d[next++] = d[i];
        d[next++] = d[i+1] + skip;
        d[next++] = take;
        // Re-evaluate the automatic short-message rule on the clipped row.
        d[next++] = backend == rma && take <= range.shortLimit ? messages : backend;
        left -= take;
        skip = 0;
    }
    require(!left, "incomplete dynamic window coverage");
    d[7] = (next - 9) / 4;
    d.resize(next);
}

void Memory::borrow(Word id, const Word *d, Word length) {
    auto [it, ok] = windows.try_emplace(id);
    require(ok, "duplicate window");
    Window &w = it->second;
    w.id = id;
    w.region = d[2];
    w.arena = &arenas.at(d[2]);
    w.user = d[3];
    w.right = d[4];
    w.group = d[5];
    require(d[6] > 0 && (w.right == add || d[6] == 1), "invalid participants");
    for (Word i = 0; i < d[6]; ++i) {
        require(d[8 + i] < static_cast<Word>(world.size), "invalid contributor rank");
        w.participants.push_back(static_cast<int>(d[8 + i]));
    }
    w.borrower = w.participants.front();
    const Word end = 8 + d[6] + 4 * d[7];
    if (length > end) {
        require(w.right == add && length > end + 1 && (d[end] == f32 || d[end] == f64),
                "invalid floating contribution layout");
        auto &order = w.ordered.emplace();
        order.type = d[end];
        order.width = length - end - 1;
        for (size_t i = 0; i < order.width; ++i) {
            const Word rank = d[end + 1 + i];
            require(rank < static_cast<Word>(world.size), "invalid floating contributor");
            order.positions[static_cast<int>(rank)].push_back(i);
        }
        require(order.positions.size() == w.participants.size(), "inconsistent floating participants");
        for (int rank : w.participants)
            require(order.positions.count(rank), "missing floating participant");
    }
    std::map<int, Word> lengths;
    bool useRma = false;
    for (Word i = 0; i < d[7]; ++i) {
        const auto row = d + 8 + d[6] + 4 * i;
        Fragment f{static_cast<int>(row[0]), row[1], row[2], row[3]};
        require(f.rank >= 0 && f.rank < world.size && f.length > 0 && f.route <= messages,
                "invalid window fragment");
        require((w.participants.size() == 1 && f.rank == w.borrower) == (f.route == local), "invalid local mapping");
        if (world.rank == f.rank)
            require(f.offset <= w.arena->size && f.length <= w.arena->size - f.offset,
                    "fragment outside arena");
        if (f.route == shared) w.mapped = true;
        if (f.route == rma) {
            useRma = true;
            w.exposed.emplace(f.rank, f.offset);
            require(w.exposed.at(f.rank) + lengths[f.rank] == f.offset,
                    "RMA exposure is not a contiguous range");
            lengths[f.rank] += f.length;
        }
        w.parts.push_back(f);
        if (world.trace && world.rank == w.borrower)
            std::fprintf(stderr, "LLVOS window=%" PRIu64 " user=%" PRIu64
                         " owner=%d elements=%" PRIu64 " route=%s\n",
                         id, w.user, f.rank, f.length, routes[f.route]);
    }
    trace.event("open", step, id, w.region, w.user, w.borrower, w.right, w.group,
                w.participants.size(), w.parts.size());
    life.event("window", step, id, w.region, w.right, w.group);
    if (w.mapped) sync(*w.arena, id);
    if (useRma) {
        const Word count = lengths[world.rank];
        // Expose only borrowed storage. The rest of the allocation may still
        // be in use by an independent task on the same rank.
        auto base = count ? w.arena->base + w.exposed.at(world.rank) : nullptr;
        mpi(MPI_Win_create(base, bytes(count), sizeof(Word), MPI_INFO_NULL, MPI_COMM_WORLD, &w.rma));
        life.event("rma-open", step, id, bytes(count), sizeof(Word));
        if (trace) trace.event("create", step, id, base ? base - w.arena->base : 0,
                               bytes(count), sizeof(Word));
    }
}

Word *Memory::mapped(Window &w, const Fragment &f) {
    if (f.route == local) return w.arena->base + f.offset;
    require(f.route == shared && w.arena->shared != MPI_WIN_NULL, "invalid shared mapping");
    Word *base = nullptr;
    MPI_Aint size;
    int unit;
    const int localRank = world.sharedRanks.at(f.rank);
    mpi(MPI_Win_shared_query(w.arena->shared, localRank, &size, &unit, &base));
    trace.event("query", step, w.id, localRank, size, unit);
    require(unit == sizeof(Word) && size >= bytes(f.offset + f.length), "invalid shared extent");
    return base + f.offset;
}

// Both message paths use the same instrumentation. Record the status
// returned by MPI on receive, including the actual count and peer.
void Memory::message(const Window &w, const Fragment &f, Word offset, Word *buffer,
                     int count, int from, int to, int tag) {
    const Word span = tag == contributionTag ? f.length : static_cast<Word>(count);
    if (world.rank == from) {
        mpi(MPI_Send(buffer, count, MPI_UINT64_T, to, tag, MPI_COMM_WORLD));
        trace.event("send", step, w.id, to, tag, count, f.rank, offset, span);
    } else {
        MPI_Status status;
        mpi(MPI_Recv(buffer, count, MPI_UINT64_T, from, tag, MPI_COMM_WORLD,
                     trace ? &status : MPI_STATUS_IGNORE));
        if (trace) {
            int received;
            mpi(MPI_Get_count(&status, MPI_UINT64_T, &received));
            trace.event("recv", step, w.id, status.MPI_SOURCE, status.MPI_TAG, received,
                        f.rank, offset, span);
            require(received == count, "unexpected MPI window payload size");
        }
    }
    if (trace) trace.data(step, w.id, buffer, count);
}

namespace {
// The fragments arrive in logical order. Bit k of count identifies a
// completed subtree of 2^k elements. Fold the remaining roots from the
// smallest upward, without inserting a zero into an odd or singleton row.
struct WindowReduction {
    Word type;
    bool maximum;
    explicit WindowReduction(Word code)
        : type(code % maximumBase), maximum(code >= maximumBase) {}
    Word combine(Word x, Word y) const {
        return maximum ? maximumWord(x, y, type) : fieldOp(x, y, type, LLVOS_FIELD_ADD);
    }
    Word sum = 0, count = 0;
    Word roots[64];
    void consume(const Word *p, size_t n) {
        if (!type && !maximum) {
            sum = std::accumulate(p, p + n, sum);
            return;
        }
        for (size_t i = 0; i < n; ++i) {
            Word x = p[i], k = 0;
            for (Word m = count; m & 1; m >>= 1, ++k)
                x = combine(roots[k], x);
            roots[k] = x;
            ++count;
        }
    }
    Word finish() const {
        if (!count) return sum;
        Word result = 0, k = 0;
        bool first = true;
        for (Word m = count; m; m >>= 1, ++k) {
            if (!(m & 1)) continue;
            result = first ? roots[k] : combine(roots[k], result);
            first = false;
        }
        return result;
    }
};
} // namespace

Word Memory::transfer(Window &w, Word value, Word type) {
    const bool isUser = world.rank == w.borrower;
    WindowReduction sum(type);
    std::vector<Word> buffer;
    for (const auto &f : w.parts) {
        if (f.route == local || f.route == shared) {
            if (isUser) {
                Word *p = mapped(w, f);
                if (w.right == read) sum.consume(p, f.length);
                else std::fill_n(p, f.length, value);
                if (trace) {
                    trace.event(w.right == read ? "load" : "store", step, w.id, f.rank,
                                f.offset, f.length);
                    trace.data(step, w.id, p, f.length);
                }
            }
            continue;
        }
        // Keep the borrower's temporary storage bounded, even for a window
        // larger than any individual rank's arena.
        for (Word pos = 0; pos < f.length; pos += chunk) {
            const int n = static_cast<int>(std::min(chunk, f.length - pos));
            if (isUser) {
                buffer.resize(n);
                if (w.right == write) std::fill(buffer.begin(), buffer.end(), value);
            }
            if (f.route == rma) {
                // Every rank participates, including zero-byte exposures.
                mpi(MPI_Win_fence(MPI_MODE_NOPRECEDE, w.rma));
                life.event("epoch-start", step, w.id, f.rank, f.offset + pos, n);
                trace.event("fence-open", step, w.id, f.rank, f.offset + pos, n);
                if (isUser) {
                    const MPI_Aint disp = f.offset - w.exposed.at(f.rank) + pos;
                    if (w.right == read) {
                        mpi(MPI_Get(buffer.data(), n, MPI_UINT64_T, f.rank, disp, n, MPI_UINT64_T, w.rma));
                        trace.event("get", step, w.id, f.rank, disp, n);
                    } else {
                        mpi(MPI_Put(buffer.data(), n, MPI_UINT64_T, f.rank, disp, n, MPI_UINT64_T, w.rma));
                        trace.event("put", step, w.id, f.rank, disp, n);
                    }
                }
                mpi(MPI_Win_fence(MPI_MODE_NOSUCCEED, w.rma));
                life.event("epoch-end", step, w.id, f.rank, f.offset + pos, n);
                trace.event("fence-close", step, w.id, f.rank, f.offset + pos, n);
                // Get data is available only after the closing fence.
                if (isUser && trace) trace.data(step, w.id, buffer.data(), n);
            } else {
                const int from = w.right == read ? f.rank : w.borrower;
                const int to = w.right == read ? w.borrower : f.rank;
                if (world.rank == from || world.rank == to) {
                    Word *p = isUser ? buffer.data() : w.arena->base + f.offset + pos;
                    message(w, f, f.offset + pos, p, n, from, to, transferTag);
                }
            }
            if (isUser && w.right == read)
                sum.consume(buffer.data(), buffer.size());
        }
    }
    if (w.mapped) sync(*w.arena, w.id);
    return sum.finish();
}

// Each participating rank contributes one partial sum per fragment. Only the
// owner mutates its arena. All ranks traverse windows and fragments in the
// same order, independent of the order in which user handles were returned.
void Memory::accumulate(Window &w) {
    std::vector<Word> ordered, incoming;
    if (w.ordered) {
        const auto &o = *w.ordered;
        require(o.issues <= ordered.max_size() / o.width, "too many floating contributions");
        // Check the common layout on every rank before the first send.
        for (const auto &[rank, indices] : o.positions)
            require(o.issues <= std::numeric_limits<int>::max() / indices.size(),
                    "floating contribution payload exceeds the MPI count limit");
    }
    for (const auto &f : w.parts) {
        Word sum = 0;
        for (int from : w.participants) {
            if (w.ordered) {
                auto &o = *w.ordered;
                const auto &indices = o.positions.at(from);
                const size_t count = o.issues * indices.size();
                if (world.rank == from) {
                    require(o.local.size() == count, "incomplete floating snapshot");
                    if (from == f.rank) {
                        trace.event("local-add", step, w.id, f.offset, f.length, w.delta);
                        trace.data(step, w.id, o.local.data(), count);
                    } else {
                        require(f.route == messages, "remote addition must execute at the owner");
                        message(w, f, f.offset, o.local.data(), static_cast<int>(count),
                                from, f.rank, contributionTag);
                    }
                } else if (world.rank == f.rank) {
                    incoming.resize(count);
                    message(w, f, f.offset, incoming.data(), static_cast<int>(count),
                            from, f.rank, contributionTag);
                }
                if (world.rank == f.rank) {
                    const auto &values = from == f.rank ? o.local : incoming;
                    ordered.resize(o.issues * o.width);
                    for (size_t k = 0; k < count; ++k)
                        ordered[(k / indices.size()) * o.width + indices[k % indices.size()]] = values[k];
                }
                continue;
            }
            if (from == f.rank) {
                if (world.rank == from) {
                    sum += w.delta;
                    trace.event("local-add", step, w.id, f.offset, f.length, w.delta);
                }
                continue;
            }
            require(f.route == messages, "remote addition must execute at the owner");
            if (world.rank == from) {
                message(w, f, f.offset, &w.delta, 1, from, f.rank, contributionTag);
            } else if (world.rank == f.rank) {
                Word delta;
                message(w, f, f.offset, &delta, 1, from, f.rank, contributionTag);
                sum += delta;
            }
        }
        if (world.rank == f.rank) {
            if (w.ordered) {
                WindowReduction tree(w.ordered->type);
                tree.consume(ordered.data(), ordered.size());
                sum = tree.finish();
            }
            for (Word j = 0; j < f.length; ++j) {
                Word &cell = w.arena->base[f.offset + j];
                const Word before = cell;
                if (!w.ordered) cell += sum;
                else if (!ordered.empty()) cell = fieldOp(before, sum, w.ordered->type, LLVOS_FIELD_ADD);
                if (trace) trace.event("apply", step, w.id, w.region, &cell - w.arena->base,
                                       before, sum, cell);
            }
        }
    }
}

void Memory::close(Word id, bool commit) {
    auto &w = windows.at(id);
    require(!w.returned, "window was already returned");
    if (w.right == add) {
        w.returned = true;
        if (!commit) return;
        const Word group = w.group;
        Arena *arena = w.arena;
        Word applied = 0, expected = 0;
        bool distributed = false;
        for (auto &[key, part] : windows) {
            if (part.right == add && part.group == group) {
                require(part.returned && part.arena == arena, "incomplete accumulation epoch");
                accumulate(part);
                for (const auto &fragment : part.parts) {
                    distributed |= fragment.route == messages;
                    if (fragment.rank == world.rank) ++applied;
                    ++expected;
                }
            }
        }
        sync(*arena, group);
        Word acknowledged = applied;
        if (distributed) {
            // Completion of a send cannot certify application at the owner.
            mpi(MPI_Allreduce(&applied, &acknowledged, 1, MPI_UINT64_T, MPI_SUM, MPI_COMM_WORLD));
            trace.event("ack", step, group, applied, acknowledged);
            require(acknowledged == expected, "incomplete owner-side reduction");
        }
        // Keep every returned loan until visibility and owner-side
        // acknowledgement have completed, including earlier closes.
        life.event("committed", step, group, distributed, applied, acknowledged);
        for (auto it = windows.begin(); it != windows.end();) {
            const auto &part = it->second;
            if (part.right == add && part.group == group) {
                const auto key = it->first;
                it = windows.erase(it);
                life.event("unwindow", step, key);
            } else ++it;
        }
        return;
    }
    if (trace && w.right == write) {
        // Every transfer has finished its fence, receive or mapping sync.
        // Observe the owner's slice while the exclusive loan is still live.
        // This also checks puts whose results are never read by the program.
        for (const auto &f : w.parts) {
            if (f.rank != world.rank) continue;
            trace.event("stored", step, id, w.region, f.offset, f.length);
            trace.data(step, id, w.arena->base + f.offset, f.length);
        }
    }
    if (w.rma != MPI_WIN_NULL) {
        mpi(MPI_Win_free(&w.rma));
        life.event("rma-free", step, id, w.rma == MPI_WIN_NULL);
        trace.event("free", step, id);
    }
    if (w.arena->shared != MPI_WIN_NULL) sync(*w.arena, id);
    windows.erase(id);
    life.event("unwindow", step, id);
}

void Memory::release(Word id) {
    auto &arena = arenas.at(id);
    for (const auto &item : windows) require(item.second.arena != &arena, "open window at release");
    for (const auto &item : slices) require(item.second.arena != &arena, "live slice argument at release");
    for (const auto &item : tasks) require(item.second.arena != &arena, "unfinished task at release");
    for (const auto &item : stencilReads) require(item.second != &arena, "stencil read at release");
    if (arena.shared != MPI_WIN_NULL) {
        mpi(MPI_Win_unlock_all(arena.shared));
        life.event("unlock", step, id);
        mpi(MPI_Win_free(&arena.shared));
        life.event("map-free", step, id, arena.shared == MPI_WIN_NULL);
    }
    arenas.erase(id);
    life.event("arena-free", step, id);
    if (world.boundedHost) {
        // No rank may reuse a domain's budget while another still owns
        // its share of this allocation, even for ordinary private arenas.
        mpi(MPI_Barrier(world.shared));
        life.event("host-release", step, id);
    }
}

// All ranks left the JIT at the same failed bound. Jobs have finished.
// Release collective resources in generation order, without committing
// any incomplete additive epoch or issuing a transfer for the failed read.
void Memory::discard() {
    tasks.clear();
    stencilReads.clear();
    slices.clear();
    for (auto &item : windows) {
        auto &w = item.second;
        if (w.rma != MPI_WIN_NULL) mpi(MPI_Win_free(&w.rma));
    }
    windows.clear();
    while (!arenas.empty()) release(arenas.begin()->first);
}

// Descriptor layouts are emitted in LLVOS/Storage.lean. No raw user IR or
// address is accepted. Check lengths before decoding variable-sized records.
void Memory::execute(Word index, const Word *d, Word n, EdgeWorker worker, RangeWorker range) {
    step = index;
    require(d && n >= 2, "empty memory command");
    const Word id = d[1];
    switch (d[0]) {
    case LLVOS_MEM_ARGUMENT:
        require(n >= 12 && (n - 9) % 3 == 0 && d[7] == (n - 9) / 3,
                "invalid slice argument descriptor");
        lend(id, d);
        break;
    case LLVOS_MEM_DISPATCH:
        require(n >= 4 && d[2] <= n - 4 && n - 4 - d[2] == d[3] && d[2] && range && d[2] <= slices.size(), "invalid slice dispatch");
        dispatch(id, d[2], d[3], d + 4, range);
        break;
    case LLVOS_MEM_RECLAIM:
        require(n == 3 && d[2] <= 1, "invalid slice wait");
        reclaim(id, d[2] != 0);
        break;
    case LLVOS_MEM_ALLOC:
        require(n == 4, "invalid allocation");
        allocate(id, d[2] != 0, d[3]);
        break;
    case LLVOS_MEM_LAUNCH:
        require(n >= 9 && (n - 9) % 3 == 0 && d[6] == (n - 9) / 3 && range, "invalid task");
        launch(id, d, range, d[n - 2]);
        break;
    case LLVOS_MEM_WAIT:
        require(n == 2, "invalid task wait");
        await(id);
        break;
    case LLVOS_MEM_BORROW:
        require(n >= 8 && d[6] <= n - 8 && d[7] <= (n - 8 - d[6]) / 4, "invalid window");
        borrow(id, d, n);
        break;
    case LLVOS_MEM_READ: {
        auto &w = windows.at(id);
        require((n == 3 || (n == 4 && d[3] >= f32 && d[3] <= maximumBase + f64)) && w.right == read,
                "invalid window read");
        trace.event(n == 4 && d[3] >= maximumBase ? "read-max" : "read", step, id, d[2]);
        Word sum = transfer(w, 0, n == 4 ? d[3] : 0);
        auto field = std::make_shared<Field>();
        if (world.rank == w.borrower) {
            field->initialize(&w.user, 1, 1, sum);
            trace.event("result", step, id, sum);
        }
        rt.publish(step, d[2], std::move(field));
        break;
    }
    case LLVOS_MEM_PUT:
        require(n == 3 && windows.at(id).right == write, "invalid window write");
        trace.event("write", step, id, d[2]);
        transfer(windows.at(id), d[2]);
        break;
    case LLVOS_MEM_ADD: {
        auto &w = windows.at(id);
        require(n >= 4 && n == 4 + 2 * d[3] && w.right == add && !w.returned,
                "invalid window addition");
        trace.event("add", step, id, d[2], d[3]);
        if (w.ordered) {
            auto &o = *w.ordered;
            const auto it = o.positions.find(world.rank);
            require((it == o.positions.end() ? 0 : it->second.size()) == d[3],
                    "wrong number of floating contributors");
            ++o.issues;
        }
        for (Word i = 0; i < d[3]; ++i) {
            const auto pid = d[4 + 2 * i], arg = d[5 + 2 * i];
            // Snapshot a scalar at contribution time. The source can now die.
            const Word value = d[2] ? rt.fields.at(arg)->at(pid) : arg;
            if (w.ordered) w.ordered->local.push_back(value);
            if (trace || !w.ordered) w.delta += value;  // Only a checksum for FP.
            trace.event("snapshot", step, id, pid, value, w.delta);
        }
        break;
    }
    case LLVOS_MEM_CLOSE:
        require(n == 3, "invalid close");
        trace.event("close", step, id, d[2]);
        close(id, d[2] != 0);
        life.event("closed-window", step, id, d[2]);
        break;
    case LLVOS_MEM_FREE:
        require(n == 2, "invalid release");
        release(id);
        break;
    case LLVOS_MEM_SHARDSUM:
    case LLVOS_MEM_SHARDFILL: {
        require(n >= 5 && d[3] <= n - 5 && (n - 5 - d[3]) % 3 == 0 &&
                d[4] == (n - 5 - d[3]) / 3, "invalid shard command");
        const bool filling = d[0] == LLVOS_MEM_SHARDFILL;
        const Word field = d[2];
        auto &arena = arenas.at(id);
        auto values = filling ? rt.fields.at(field) : std::make_shared<Field>();
        // Include every owned PID in a sum, even those with no intersection.
        require(!filling || d[3] == 0, "invalid shard fill");
        if (!filling) values->initialize(d + 5, d[3]);
        for (Word i = 0; i < d[4]; ++i) {
            const auto row = d + 5 + d[3] + 3 * i;
            const Word pid = row[0], offset = row[1], count = row[2];
            require(count && offset <= arena.size && count <= arena.size - offset,
                    "invalid shard range");
            auto base = arena.base + offset;
            auto &value = values->at(pid);
            if (filling) std::fill_n(base, count, value);
            else value = std::accumulate(base, base + count, Word{0});
            if (trace) {
                trace.event(filling ? "shard-write" : "shard-read", step, id,
                            field, pid, offset, count);
                trace.data(step, id, base, count);
            }
        }
        if (!filling) {
            rt.publish(step, field, std::move(values));
            if (world.protocolTrace)
                for (const auto &[pid, value] : *rt.fields.at(field))
                    world.protocolTrace.event("published", step, field, pid, value);
        }
        break;
    }
    case LLVOS_MEM_STARTREAD:
        require(n == 3 && stencilReads.emplace(id, &arenas.at(d[2])).second,
                "invalid stencil read loan");
        life.event("stencil-read", step, id, d[2]);
        break;
    case LLVOS_MEM_STENCIL: {
        require(n >= 11 && (n - 11) % 7 == 0 && d[5] == (n - 11) / 7 &&
                d[n-1] <= f64 && range, "invalid stencil");
        const Word reads = d[n-5], halo = d[n-4];
        require(reads && reads <= id && halo <= 1 && (worker != nullptr) == (halo != 0),
                "invalid stencil inputs");
        stencil(id, d, worker, range, d[n-2], reads, halo != 0, d[n-3]);
        break;
    }
    case LLVOS_MEM_FINISHREAD:
        // Return each read after the next slot (task or read) has retired.
        require(n == 3 && !tasks.count(id + 1) && !stencilReads.count(id + 1) &&
                stencilReads.at(id) == &arenas.at(d[2]), "invalid stencil read return");
        stencilReads.erase(id);
        life.event("stencil-return", step, id, d[2]);
        break;
    default: fatal("unsupported memory command");
    }
}

} // namespace llvos
