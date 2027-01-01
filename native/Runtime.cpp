#include "Runtime.hpp"
#include "LLVOSABI.h"
#include "Memory.hpp"
#include <algorithm>
#include <cfenv>
#include <chrono>
#include <cinttypes>
#include <climits>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <limits>

#if defined(__FAST_MATH__) || (defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__)
#error "LLVOS floating-point operations require strict IEEE arithmetic"
#endif

namespace llvos {

Pool::Pool() {
    // Establish round-to-nearest and gradual underflow for this thread
    // and for both worker threads, which inherit its floating environment.
    require(std::fesetenv(FE_DFL_ENV) == 0, "cannot initialize the floating-point environment");
    // At most two background tasks can run concurrently on one rank.
    for (int i = 0; i < 2; ++i) workers.emplace_back([this] { run(); });
}

Pool::~Pool() { join(); }

size_t Pool::join() {
    {
        std::lock_guard<std::mutex> guard(mutex);
        stopped = true;
    }
    ready.notify_all();
    size_t joined = 0;
    for (auto &worker : workers) {
        if (!worker.joinable()) continue;
        worker.join();
        ++joined;
    }
    return joined;
}

void Pool::run() {
    for (;;) {
        std::packaged_task<Word()> job;
        {
            std::unique_lock<std::mutex> guard(mutex);
            ready.wait(guard, [this] { return stopped || !queue.empty(); });
            if (queue.empty()) return;
            job = std::move(queue.front());
            queue.pop();
        }
        job();
    }
}

std::future<Word> Pool::submit(std::packaged_task<Word()> job) {
    auto done = job.get_future();
    {
        std::lock_guard<std::mutex> guard(mutex);
        queue.push(std::move(job));
    }
    ready.notify_one();
    return done;
}

Runtime::Runtime(const World &w) : world(w), memory(std::make_unique<Memory>(*this)) {
    world.lifetimeTrace.event("workers", 0, 0, pool.size());
}
Runtime::~Runtime() = default;

void Runtime::advance(Word &step) {
    if (flow.active) step = pc;
    require(step != UINT64_MAX, "operation generation exhausted");
    if (world.lifetimeTrace) require(pc == step, "inconsistent callback position");
    pc = step + 1;
}

void Runtime::progress(Word step, Word site, Pending &group, bool blocking) {
    if (group.completed || group.requests.empty()) return;
    group.progress(blocking);
    if (group.completed && world.lifetimeTrace) {
        const auto cleared = std::count(group.requests.begin(), group.requests.end(), MPI_REQUEST_NULL);
        world.lifetimeTrace.event("retired", step, site, group.requests.size(), blocking, cleared);
    }
}

Word Runtime::complete(std::future<Word> &job, Word step) {
    while (job.wait_for(std::chrono::microseconds(100)) != std::future_status::ready) {
        for (auto &[id, item] : pending) progress(step, id, item, false);
    }
    return job.get();
}

void Runtime::publish(Word step, Word site, std::shared_ptr<Field> values) {
    require(fields.emplace(site, std::move(values)).second, "duplicate field");
    if (world.lifetimeTrace) world.lifetimeTrace.event("field", step, site, fields.at(site)->size());
}

// C++ exceptions must never unwind through generated LLVM frames.
template<class F> static auto guarded(F &&f) -> decltype(f()) {
    try { return f(); }
    catch (const std::exception &e) { fatal(e.what()); }
    catch (...) { fatal("unexpected native exception"); }
}

// Workers take a scalar, the PID itself, or a snapshot of a field at that
// PID. Inline results remain private to their ticket until the explicit wait.
static void spawn(Runtime *rt, Word step, Word site, Worker worker, const Word *members,
                  Word count, Word kind, Word value, Word pooled) {
    guarded([&] {
        require(kind <= 2 && (!count || (members && worker)), "invalid spawn descriptor");
        rt->advance(step);
        if (rt->flow.active) {
            if (kind == 0) value = rt->flow.resolve(site, value);
            if (kind == 2) value = rt->flow.lookup(value);
            site = rt->flow.issue(site);
        }
        auto [it, fresh] = rt->pending.try_emplace(site);
        require(fresh, "duplicate group");
        auto &group = it->second;
        group.localMembers = count;
        group.result->initialize(members, count);
        const auto &life = rt->world.lifetimeTrace;
        life.event("group", step, site);
        const Field *src = kind == 2 && count ? rt->fields.at(value).get() : nullptr;
        for (Word i = 0; i < count; ++i) {
            const Word pid = members[i];
            const Word x = src ? src->at(pid) : kind == 1 ? pid : value;
            life.event("job", step, site, pid);
            if (pooled) {
                auto job = rt->pool.submit(std::packaged_task<Word()>([=] { return worker(x); }));
                require(group.jobs.emplace(pid, std::move(job)).second, "duplicate logical PID");
            } else {
                group.result->at(pid) = worker(x);
            }
        }
    });
}

static void checkBits(Word type, Word bits) {
    require(type != f32 || bits <= UINT32_MAX, "f32 payload exceeds 32 bits");
}

static void printField(Runtime *rt, Word site, Word type) {
    guarded([&] {
        require(type <= f64, "invalid print type");
        const auto &values = *rt->fields.at(site);
        if (values.empty()) return;
        require(rt->world.stdoutOpen, "cannot write results to closed stdout");
        for (auto [pid, value] : values) {
            checkBits(type, value);
            const int written = type == LLVOS_TYPE_I64
                ? std::printf("rank=%d pid=%" PRIu64 " site=%" PRIu64 " result=%" PRIu64 "\n",
                              rt->world.rank, pid, site, value)
                : std::printf("rank=%d pid=%" PRIu64 " site=%" PRIu64 " result=f0x%0*" PRIx64 "\n",
                              rt->world.rank, pid, site, type == f32 ? 8 : 16, value);
            require(written >= 0, "failed to write result to stdout");
        }
        require(std::fflush(stdout) == 0, "failed to flush results to stdout");
    });
}

static void show(Runtime *rt, Word site, Word type) {
    ++rt->pc;
    printField(rt, site, type);
}

static void drop(Runtime *rt, Word step, Word site, Word reason) {
    auto field = rt->fields.find(site);
    require(field != rt->fields.end() && field->second.use_count() == 1, "field is missing or still borrowed");
    rt->fields.erase(field);
    rt->world.lifetimeTrace.event("drop", step, site, reason);
}

static void release(Runtime *rt, Word site) {
    guarded([&] {
        if (rt->flow.active) site = rt->flow.lookup(site);
        drop(rt, rt->pc++, site, 0);
    });
}

// The integer trace schema predates the type suffix.
template<class... Args>
static void exchangeEvent(const RankTrace &trace, Word type, const char *kind, Args... args) {
    if (type) trace.event(kind, args..., type);
    else trace.event(kind, args...);
}

static void wait(Runtime *rt, Word step, Word site, Word expected, Word print, Word type) {
    guarded([&] {
        rt->advance(step);
        if (rt->flow.active) site = rt->flow.lookup(site);
        auto &group = rt->pending.at(site);
        require(type <= f64, "invalid wait type");
        if (group.loan)
            require(type == (group.capture ? group.capture->type : 0), "exchange type mismatch");
        const auto &life = rt->world.lifetimeTrace;
        const auto &trace = rt->world.protocolTrace;
        trace.event("wait", step, site, expected, print);
        life.event("waiting", step, site);
        if (life && !group.loan && group.jobs.empty())
            for (const auto &item : *group.result)
                life.event("job-done", step, site, item.first);
        for (auto &[pid, job] : group.jobs) {
            group.result->at(pid) = rt->complete(job, step);
            life.event("job-done", step, site, pid);
        }
        rt->progress(step, site, group, true);
        if (group.capture && !group.requests.empty()) {
            const auto &obs = *group.capture;
            require(group.completed, "exchange requests are still active");
            trace.event("completed", step, site, obs.issued, group.requests.size());
            // Request order within this ticket, independent of the order
            // in which other tickets complete or their waits are consumed.
            for (size_t i = 0; i < obs.receives.size(); ++i) {
                const auto &slot = obs.receives[i];
                const auto &status = obs.statuses[i];
                const int count = receivedOne(status, type == f32 ? MPI_UINT32_T : MPI_UINT64_T,
                                              slot.peer, 0);
                exchangeEvent(trace, type, "received", step, site, group.source, obs.direction,
                              slot.source, slot.destination, status.MPI_SOURCE, status.MPI_TAG,
                              count, group.result->at(slot.destination), obs.issued);
            }
        }
        const Word local = group.result->size();
        if (!group.loan)
            require(local == group.localMembers, "local spawn membership mismatch");
        // Protocol recording is agreed by all ranks before startup. A
        // recorded join always describes an actual membership collective.
        if (group.loan || trace) {
            Word total = 0;
            mpi(MPI_Allreduce(&local, &total, 1, MPI_UINT64_T, MPI_SUM, MPI_COMM_WORLD));
            trace.event("join", step, site, expected, print, local, total);
            require(total == expected, "logical group membership mismatch");
        }
        rt->publish(step, site, std::move(group.result));
        if (trace || type == f32)
            for (const auto &[pid, value] : *rt->fields.at(site)) {
                checkBits(type, value);
                trace.event("published", step, site, pid, value);
            }
        if (group.loan) {
            const auto &source = rt->fields.at(group.source);
            require(source == group.loan, "exchange read loan changed source");
            group.loan.reset();
            if (life) life.event("read-return", step, site, group.source, source.use_count() - 1);
        }
        rt->pending.erase(site);
        life.event("waited", step, site);
        if (print) {
            printField(rt, site, type);
            drop(rt, step, site, 1);
        }
    });
}

static void exchange(Runtime *rt, Word step, Word site, Word src, Word direction,
                     const Word *table, Word count, Word type) {
    guarded([&] {
        require(count <= INT_MAX / 2, "MPI request count exceeds the native limit");
        require(type <= f64 && direction <= 5 && (table || !count), "invalid exchange descriptor");
        rt->advance(step);
        if (rt->flow.active) {
            src = rt->flow.lookup(src);
            site = rt->flow.issue(site);
        }
        require(rt->pending.try_emplace(site).second, "duplicate exchange");
        auto &group = rt->pending.at(site);
        const auto &life = rt->world.lifetimeTrace;
        const auto &trace = rt->world.protocolTrace;
        if (trace || type) {
            exchangeEvent(trace, type, "exchange", step, site, src, direction, count);
            group.capture = std::make_unique<ExchangeCapture>();
            group.capture->issued = step;
            group.capture->direction = direction;
            group.capture->type = type;
        }
        group.source = src;
        group.loan = rt->fields.at(src);
        if (life) life.event("read-loan", step, site, src, group.loan.use_count() - 1);
        group.requests.reserve(2 * count);
        group.result->initialize(table, count, 5);
        constexpr Word local = UINT64_MAX, absent = UINT64_MAX;
        constexpr int tag = 0, words = 1;
        // Each row is [pid, incoming source, destination, receive rank, send rank].
        // All ones in a PID column marks a boundary. In a rank column it
        // means no remote peer, including a colocated logical neighbor.
        // Both ends post messages in increasing logical source order. Every
        // operation is issued by one thread in global program order. Thus a
        // fixed tag suffices even when many logical edges have the same peer.
        std::vector<const Word *> receives, sends;
        for (Word i = 0; i < count; ++i) {
            auto row = table + 5 * i;
            if (row[1] == absent) {
                require(direction >= 2 && row[3] == local, "invalid missing input");
                trace.event("boundary", step, site, src, direction, row[0], 0);
            } else if (row[3] == local) {
                const Word value = group.loan->at(row[1]);
                group.result->at(row[0]) = value;
                trace.event("copy", step, site, src, direction, row[1], row[0], value);
            } else receives.push_back(row);
            if (row[2] == absent) {
                require(direction >= 2 && row[4] == local, "invalid missing output");
                trace.event("no-send", step, site, src, direction, row[0]);
            } else if (row[4] != local) sends.push_back(row);
        }
        const auto datatype = type == f32 ? MPI_UINT32_T : MPI_UINT64_T;
        if (type == f32) group.capture->wire32.resize(receives.size() + sends.size());
        std::sort(receives.begin(), receives.end(), [](auto a, auto b) { return a[1] < b[1]; });
        for (const auto row : receives) {
            require(row[3] < static_cast<Word>(rt->world.size), "invalid receive rank");
            const int peer = static_cast<int>(row[3]);
            void *buffer = &group.result->at(row[0]);
            if (type == f32) buffer = &group.capture->wire32[group.requests.size()];
            group.requests.push_back(MPI_REQUEST_NULL);
            mpi(MPI_Irecv(buffer, words, datatype, peer, tag,
                          MPI_COMM_WORLD, &group.requests.back()));
            life.event("request", step, site, group.requests.size() - 1, 0, peer);
            if (group.capture) group.capture->receives.push_back({row[1], row[0], peer});
            exchangeEvent(trace, type, "irecv", step, site, src, direction, row[1], row[0],
                          peer, tag, words);
        }
        // Match Protocol.Plan.fifo even if a placement enumerates a fiber
        // in an order other than increasing PID.
        std::sort(sends.begin(), sends.end(), [](auto a, auto b) { return a[0] < b[0]; });
        for (const auto row : sends) {
            require(row[4] < static_cast<Word>(rt->world.size), "invalid send rank");
            const int peer = static_cast<int>(row[4]);
            const Word &value = group.loan->at(row[0]);
            const Word snapshot = trace ? value : 0;
            const void *buffer = &value;
            if (type == f32) {
                checkBits(type, value);
                auto &bits = group.capture->wire32[group.requests.size()];
                bits = static_cast<uint32_t>(value);
                buffer = &bits;
            }
            group.requests.push_back(MPI_REQUEST_NULL);
            mpi(MPI_Isend(buffer, words, datatype, peer, tag,
                          MPI_COMM_WORLD, &group.requests.back()));
            life.event("request", step, site, group.requests.size() - 1, 1, peer);
            exchangeEvent(trace, type, "isend", step, site, src, direction, row[0], row[2],
                          peer, tag, words, snapshot);
        }
        if (group.capture) group.capture->statuses.resize(group.requests.size());
    });
}

// C++17 bit copies keep the field representation independent of byte order.
// Each operation rounds once at its own precision. Only arithmetic results
// canonicalize NaNs, so identity, transport and unpaired leaves preserve bits.
template<class Float, class Bits>
static Bits calculate(Bits x, Bits y, Word op) {
    static_assert(sizeof(Float) == sizeof(Bits) && std::numeric_limits<Float>::is_iec559);
    Float a, b;
    std::memcpy(&a, &x, sizeof(a));
    std::memcpy(&b, &y, sizeof(b));
    const Float result = op == LLVOS_FIELD_ADD ? a + b : a * b;
    if (std::isnan(result)) {
        if constexpr (sizeof(Bits) == 4) return UINT32_C(0x7fc00000);
        else return UINT64_C(0x7ff8000000000000);
    }
    Bits bits;
    std::memcpy(&bits, &result, sizeof(bits));
    return bits;
}

// Order non-NaN IEEE encodings directly. This also orders -0 before
// +0 and never quiets a signaling NaN on an unpaired leaf.
Word maximumWord(Word x, Word y, Word type) {
    if (!type) return std::max(x, y);
    checkBits(type, x);
    checkBits(type, y);
    const Word sign = type == f32 ? UINT32_C(0x80000000) : UINT64_C(0x8000000000000000);
    const Word inf = type == f32 ? UINT32_C(0x7f800000) : UINT64_C(0x7ff0000000000000);
    if ((x & ~sign) > inf || (y & ~sign) > inf)
        return type == f32 ? UINT32_C(0x7fc00000) : UINT64_C(0x7ff8000000000000);
    if ((x ^ y) & sign) return (x & sign) ? y : x;
    return (x & sign) ? std::min(x, y) : std::max(x, y);
}

Word fieldOp(Word x, Word y, Word type, Word op) {
    if (type == LLVOS_TYPE_I64) return x + y;
    if (type == f32) {
        checkBits(type, x);
        checkBits(type, y);
        return calculate<float>(static_cast<uint32_t>(x), static_cast<uint32_t>(y), op);
    }
    return calculate<double>(x, y, op);
}

static void fieldAdd(Runtime *rt, Word step, Word dest, Word left, Word right, Word type, Word op) {
    guarded([&] {
        rt->advance(step);
        if (rt->flow.active) {
            left = rt->flow.lookup(left);
            right = rt->flow.lookup(right);
            dest = rt->flow.issue(dest);
        }
        require(type <= f64 && (op == LLVOS_FIELD_ADD || (type && op == LLVOS_FIELD_MUL)), "invalid field operation");
        const auto &life = rt->world.lifetimeTrace;
        if (type) life.event("fp-field", step, dest, left, right, type, op);
        else life.event("field-add", step, dest, left, right);
        const auto &a = *rt->fields.at(left);
        const auto &b = *rt->fields.at(right);
        auto field = std::make_shared<Field>();
        field->combine(a, b, type, op);
        rt->publish(step, dest, std::move(field));
        const auto &trace = rt->world.protocolTrace;
        if (trace)
            for (const auto &[pid, value] : *rt->fields.at(dest))
                trace.event("published", step, dest, pid, value);
    });
}

// Both endpoints post edges for a peer in increasing left PID order.
// Tag 4 is independent of in-flight exchanges, Windows and stencil halos,
// and is reused after each stage's Waitall.
struct TreePair {
    Word left, right;
    int leftRank, rightRank;
};

template<class Bits>
static void pairReduce(Runtime *rt, Word step, Word dest, Word src, Word root, Word type,
                       const Word *table, Word stages, bool maximum) {
    const auto &trace = rt->world.protocolTrace;
    const auto &life = rt->world.lifetimeTrace;
    const int rank = rt->world.rank;
    const Word size = rt->world.size;
    const auto datatype = sizeof(Bits) == 4 ? MPI_UINT32_T : MPI_UINT64_T;
    constexpr int tag = 4;
    require(stages <= 64 && (stages != 0) == (table != nullptr), "invalid reduction stages");
    // Never mutate the input field: another exchange can still hold a loan.
    if (maximum) trace.event("max-begin", step, dest, src, type);
    auto partials = std::make_shared<Field>(*rt->fields.at(src));
    for (const auto &[pid, value] : *partials) {
        checkBits(type, value);
        trace.event("fp-term", step, dest, src, pid, value);
    }
    life.event(maximum ? "max-begin" : "fp-begin", step, dest, src, type);
    for (Word k = 0; k < stages; ++k) {
        const Word stride = Word{1} << k;
        // Left PIDs are multiples of twice the stride. Build the mask
        // without doubling the largest representable power of two.
        const Word lowBits = stride | (stride - 1);
        const Word n = *table++;
        require(n <= partials->size(), "too many pairs in reduction stage");
        std::vector<TreePair> pairs;
        pairs.reserve(n);
        size_t receives = 0, sends = 0;
        for (Word i = 0; i < n; ++i, table += 4) {
            const Word left = table[0], right = table[1];
            require(right > left && right - left == stride && (left & lowBits) == 0 &&
                    (!i || left > pairs.back().left), "invalid reduction pair");
            require(table[2] < size && table[3] < size, "invalid reduction rank");
            const int a = static_cast<int>(table[2]), b = static_cast<int>(table[3]);
            require(a == rank || b == rank, "nonlocal reduction pair");
            pairs.push_back({left, right, a, b});
            if (a != rank) ++sends;
            if (b != rank) ++receives;
        }
        const auto requests = receives + sends;
        require(requests <= INT_MAX, "too many reduction requests");
        trace.event("fp-stage", step, dest, src, type, stride, receives, sends, n - requests);
        life.event("fp-stage", step, dest, stride, receives, sends);
        std::vector<Bits> wire(requests);
        if (requests) {
            std::vector<MPI_Request> active(requests, MPI_REQUEST_NULL);
            std::vector<MPI_Status> statuses(requests);
            size_t i = 0;
            for (const auto &[left, right, a, b] : pairs) {
                if (b == rank) continue;
                mpi(MPI_Irecv(&wire[i], 1, datatype, b, tag, MPI_COMM_WORLD, &active[i]));
                trace.event("fp-irecv", step, dest, stride, left, right, b, tag, 1, type, i);
                life.event("fp-request", step, dest, stride, i, 0, b);
                ++i;
            }
            for (const auto &[left, right, a, b] : pairs) {
                if (a == rank) continue;
                const Word bits = partials->at(right);
                wire[i] = static_cast<Bits>(bits);
                mpi(MPI_Isend(&wire[i], 1, datatype, a, tag, MPI_COMM_WORLD, &active[i]));
                trace.event("fp-isend", step, dest, stride, left, right, a, tag, 1, type, i, bits);
                life.event("fp-request", step, dest, stride, i, 1, a);
                ++i;
            }
            mpi(MPI_Waitall(static_cast<int>(requests), active.data(), statuses.data()));
            trace.event("fp-completed", step, dest, stride, requests);
            i = 0;
            for (const auto &[left, right, a, b] : pairs) {
                if (b == rank) continue;
                const auto &status = statuses[i];
                const int count = receivedOne(status, datatype, b, tag);
                trace.event("fp-received", step, dest, stride, left, right, status.MPI_SOURCE,
                            status.MPI_TAG, count, type, i, wire[i]);
                ++i;
            }
            const size_t cleared = std::count(active.begin(), active.end(), MPI_REQUEST_NULL);
            require(cleared == requests, "reduction request still active");
            life.event("fp-retired", step, dest, stride, requests, cleared);
        }
        // Local pairs and incoming partial sums share one deterministic
        // addition order. A PID without a partner keeps its exact bit pattern.
        size_t next = 0;
        for (const auto &[left, right, a, b] : pairs) {
            if (a == rank) {
                auto &lhs = partials->at(left);
                const Word rhs = b == rank ? partials->at(right) : wire[next++];
                const Word result = maximum ? maximumWord(lhs, rhs, type) : fieldOp(lhs, rhs, type, LLVOS_FIELD_ADD);
                trace.event(maximum ? "max-pair" : "fp-add", step, dest, stride, left, right, lhs, rhs, result);
                lhs = result;
            }
        }
        partials->retire(stride, n - receives);
        life.event("fp-end", step, dest, stride);
    }
    const bool owner = static_cast<Word>(rank) == root;
    require(owner ? partials->size() == 1 && partials->begin()->first == 0 : partials->empty(),
            "invalid final reduction membership");
    rt->publish(step, dest, std::move(partials));
    if (owner) trace.event("root", step, dest, 0, rt->fields.at(dest)->at(0));
}

static void reduce(Runtime *rt, Word step, Word dest, Word src, Word root, Word type,
                   const Word *table, Word stages) {
    guarded([&] {
        rt->advance(step);
        if (rt->flow.active) {
            src = rt->flow.lookup(src);
            dest = rt->flow.issue(dest);
        }
        require(root < static_cast<Word>(rt->world.size), "invalid reduction root");
        const bool maximum = type >= maximumBase;
        if (maximum) type -= maximumBase;
        require(type <= f64, "invalid reduction type");
        if (type == f32) return pairReduce<uint32_t>(rt, step, dest, src, root, type, table, stages, maximum);
        if (type == f64 || maximum)
            return pairReduce<uint64_t>(rt, step, dest, src, root, type, table, stages, maximum);
        require(type == LLVOS_TYPE_I64 && !table && !stages, "invalid integer reduction descriptor");
        const auto &trace = rt->world.protocolTrace;
        Word local = 0, total = 0;
        for (const auto &[pid, value] : *rt->fields.at(src)) {
            local += value;
            trace.event("term", step, dest, src, pid, value, local);
        }
        constexpr int count = 1;
        mpi(MPI_Reduce(&local, &total, count, MPI_UINT64_T, MPI_SUM, static_cast<int>(root), MPI_COMM_WORLD));
        trace.event("reduce", step, dest, src, root, count, local);
        auto field = std::make_shared<Field>();
        const Word zero = 0;
        if (rt->world.rank == static_cast<int>(root)) field->initialize(&zero, 1, 1, total);
        rt->publish(step, dest, std::move(field));
        if (trace)
            for (const auto &[pid, value] : *rt->fields.at(dest))
                trace.event("root", step, dest, pid, value);
    });
}

// The reduction or Window borrower has already rounded the result. Broadcast its
// representation to every rank (including empty ones) without arithmetic.
static void broadcast(Runtime *rt, Word step, Word dest, Word src, Word root, Word type,
                      const Word *pids, Word count) {
    guarded([&] {
        rt->advance(step);
        if (rt->flow.active) {
            src = rt->flow.lookup(src);
            dest = rt->flow.issue(dest);
        }
        require(type <= f64 && root < static_cast<Word>(rt->world.size), "invalid broadcast");
        const auto &source = *rt->fields.at(src);
        const bool owner = rt->world.rank == static_cast<int>(root);
        require(source.size() == (owner ? 1u : 0u), "invalid broadcast source");
        Word value = owner ? source.begin()->second : 0;
        checkBits(type, value);
        rt->world.lifetimeTrace.event("broadcast", step, dest, src, root, type);
        if (type == f32) {
            auto bits = static_cast<uint32_t>(value);
            mpi(MPI_Bcast(&bits, 1, MPI_UINT32_T, static_cast<int>(root), MPI_COMM_WORLD));
            value = bits;
        } else {
            mpi(MPI_Bcast(&value, 1, MPI_UINT64_T, static_cast<int>(root), MPI_COMM_WORLD));
        }
        const auto &trace = rt->world.protocolTrace;
        trace.event("broadcast", step, dest, src, root, type, value);
        rt->flow.replica = value; // Also on ranks whose local PID set is empty.
        auto field = std::make_shared<Field>();
        field->initialize(pids, count, 1, value);
        rt->publish(step, dest, std::move(field));
        if (trace)
            for (const auto &[pid, bits] : *rt->fields.at(dest))
                trace.event("published", step, dest, pid, bits);
    });
}

static void memoryOp(Runtime *rt, Word step, const Word *args, Word size, EdgeWorker worker, RangeWorker range) {
    guarded([&] {
        rt->advance(step);
        std::vector<Word> resolved;
        if (rt->flow.active) {
            require(args && size >= 2, "empty control descriptor");
            resolved.assign(args, args + size);
            rt->flow.translate(resolved);
            args = resolved.data();
            size = resolved.size();
        }
        if (args && size >= 2) rt->world.protocolTrace.event("memory", step, args[1], args[0]);
        rt->memory->execute(step, args, size, worker, range);
    });
}

// The layout is shared with Control.Specialize. Dynamic resource numbers
// are never reused, even when the JIT executes the same static call again.
static Word control(Runtime *rt, Word op, Word id, Word value, const Word *data, Word count) {
    return guarded([&]() -> Word {
        auto &f = rt->flow;
        const auto &trace = rt->world.protocolTrace;
        switch (op) {
        case LLVOS_CONTROL_BLOCK:
            if (!f.active) {
                require(id == 0, "control did not start at entry");
                f.sites.assign(value, UINT64_MAX);
                f.active = true;
            }
            trace.event("flow-block", rt->pc, id);
            break;
        case LLVOS_CONTROL_EDGE: {
            trace.event("flow-edge", rt->pc, id, value);
            if (!count) break;
            require(data && data[0] < count && (count - data[0] - 1) % 2 == 0, "invalid phi descriptor");
            for (Word i = 1; i <= data[0]; ++i) release(rt, data[i]);
            std::vector<Word> inputs;
            for (Word i = data[0] + 1; i < count; i += 2) inputs.push_back(f.lookup(data[i]));
            for (Word i = data[0] + 1, j = 0; i < count; i += 2) f.sites.at(data[i+1]) = inputs[j++];
            break;
        }
        case LLVOS_CONTROL_FINISH:
            trace.event("flow-ret", rt->pc, id);
            break;
        case LLVOS_CONTROL_READ: {
            const Word site = f.lookup(id);
            const Word x = value == UINT64_MAX ? f.replica : rt->fields.at(site)->at(value);
            trace.event("flow-read", rt->pc, site, value, x);
            return x;
        }
        case LLVOS_CONTROL_PRINT: {
            const Word site = f.lookup(id);
            printField(rt, site, value);
            trace.event("flow-print", rt->pc, site);
            break;
        }
        case LLVOS_CONTROL_DECIDE: case LLVOS_CONTROL_RECEIVE:
            return f.choose(rt->world, rt->pc, op == LLVOS_CONTROL_DECIDE, id, value, data, count);
        case LLVOS_CONTROL_ARGUMENT:
            require((f.argumentSite == UINT64_MAX || f.argumentSite == id) && id < f.sites.size(), "invalid argument site");
            f.argumentSite = id;
            f.arguments.push_back(value);
            trace.event("flow-argument", rt->pc, id, value);
            break;
        case LLVOS_CONTROL_READRANGE: {
            require(!f.readRange && data && count == 5 && id < f.sites.size(),
                    "invalid dynamic read site");
            const Word first = data[0], length = data[1], words = data[2], line = data[3];
            const Word visit = ++f.visits[id];
            // Check both extrema in one collective before entering a
            // route-specific operation. No offset addition until it fits.
            const Word pair[] = {value, ~value};
            Word limits[2];
            mpi(MPI_Allreduce(pair, limits, 2, MPI_UINT64_T, MPI_MIN, MPI_COMM_WORLD));
            if (limits[0] != ~limits[1] || !words || words > length || value > length - words) {
                f.rejected = true;
                if (!rt->world.rank)
                    std::fprintf(stderr, "LLVOS line %" PRIu64 ": read window iteration %" PRIu64
                                 ", offset %" PRIu64 " count %" PRIu64 " %s slice of length %" PRIu64 "\n",
                                 line, visit, value, words, limits[0] != ~limits[1] ?
                                 "differs across ranks for" : "outside", length);
                return 1;
            }
            f.readRange = Control::ReadRange{id, value, words, data[4]};
            trace.event("flow-window", rt->pc, id, visit, value, first + value, words);
            break;
        }
        case LLVOS_CONTROL_ALLOC: case LLVOS_CONTROL_STORE: case LLVOS_CONTROL_LOAD: case LLVOS_CONTROL_FREE:
            return f.scratch(rt->world, rt->pc, op, id, count, value);
        case LLVOS_CONTROL_REJECTED: return f.rejected;
        default: throw std::runtime_error("invalid control operation");
        }
        return 0;
    });
}

void Runtime::execute(Entry entry) {
    require(entry(llvos_supports, this, spawn, wait, exchange, reduce, show, release, memoryOp,
                  fieldAdd, broadcast, control) == 1, "unsupported rank ABI or operation");
    if (flow.rejected) {
        for (auto &[site, group] : pending) progress(pc, site, group, true);
        pool.join();
        pending.clear();
        memory->discard();
        return;
    }
    require(!flow.readRange && flow.argumentSite == UINT64_MAX, "argument never consumed");
    require(flow.buffers.empty(), "rank-private allocation still live");
    const auto &life = world.lifetimeTrace;
    life.event("drain", 0, 0, pending.size(), memory->taskCount(), memory->windowCount(),
               memory->arenaCount(), fields.size());
    require(pending.empty() && memory->empty(), "resources still live at shutdown");
    while (!fields.empty()) drop(this, pc, fields.begin()->first, 2);
    const auto joined = pool.join();
    life.event("joined", 0, 0, joined, fields.size());
}

} // namespace llvos
