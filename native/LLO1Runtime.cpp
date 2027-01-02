// Distributed storage and the callback table for the verified LLVM entry.
#include "LLO1Runtime.hpp"
#include <cmath>
#include <stdexcept>

namespace llvos::cpu {

bool World::same(const std::string &local) const {
    Word length = local.size();
    MPI_Bcast(&length, 1, MPI_UINT64_T, 0, comm);
    if (!unanimous(length == local.size())) return false;
    std::array<char, 4096> bytes;
    bool match = true;
    for (size_t i = 0; i < length; i += bytes.size()) {
        auto n = std::min(bytes.size(), local.size() - i);
        if (!rank) std::copy_n(local.data() + i, n, bytes.data());
        MPI_Bcast(bytes.data(), static_cast<int>(n), MPI_BYTE, 0, comm);
        match &= std::equal(bytes.data(), bytes.data() + n, local.data() + i);
    }
    return unanimous(match);
}

void World::broadcast(Byte *ptr, size_t bytes, int root) const {
    constexpr size_t chunk = 1u << 26;
    for (size_t i = 0; i < bytes; i += chunk)
        MPI_Bcast(ptr + i, static_cast<int>(std::min(chunk, bytes - i)), MPI_BYTE, root, comm);
}

Byte *Storage::at(Word index) {
    auto it = std::upper_bound(chunks.begin(), chunks.end(), index,
        [](Word i, const Chunk &c) { return i < c.start; });
    auto &c = *std::prev(it);
    return c.bytes.data() + (index - c.start) * width(type);
}

Word Runtime::partition(Word length, Word count, Word index) {
    const Word q = length / count, r = length % count, cut = (q + 1) * r;
    return index < cut ? index / (q + 1) : r + (index - cut) / q;
}

int Runtime::owner(Word length, Word index) const {
    return host(partition(length, processes, index));
}

Slice *Runtime::view(std::shared_ptr<Storage> root, Word start, Word length) {
    auto s = std::make_unique<Slice>();
    s->root = std::move(root);
    s->start = start;
    s->length = length;
    auto *handle = s.get();
    slices.emplace(handle, std::move(s));
    return handle;
}

Slice *Runtime::create(Word length, unsigned type, Word initial, Word *request) {
    auto root = std::make_shared<Storage>();
    root->id = nextRegion++;
    root->type = type;
    root->length = length;
    const Word q = length / processes, r = length % processes;
    const Word stride = placement.empty() ? ranks : 1;
    const auto w = width(type);
    for (Word p = placement.empty() ? rank : 0; p < std::min(processes, length); p += stride) {
        if (host(p) != rank) continue;
        const Word first = q*p + std::min(p, r), n = q + (p < r);
        if (request) *request = n*w;
        root->chunks.push_back({first, Bytes(n*w)});
        if (request) *request = 0;
        if (initial) {
            auto &data = root->chunks.back().bytes;
            for (Word i = 0; i < n; ++i) write(data.data() + i*w, w, initial);
        }
    }
    return view(std::move(root), 0, length);
}

// One collective per participating contiguous partition, never from inside
// divergent kernel control flow. For generated outputs the first output's
// partition owns each computation, even if the destination layout differs.
void Runtime::gather(Slice &s, Bytes &out, bool fromMemory) {
    if (!s.length) return;
    const size_t w = out.size() / s.length;
    partitions(s.root->length, s.start, s.length, [&](Word first, Word count, int source) {
        auto *ptr = out.data() + (first - s.start)*w;
        if (fromMemory && source == rank) std::memcpy(ptr, s.root->at(first), count*w);
        broadcast(ptr, count*w, source);
    });
}

// Local staging is packed in the root's ascending chunk order. A split
// changes only the covered coordinates. It never moves committed data.
template<class F>
static Word localPieces(const Slice &s, F &&visit) {
    Word local = 0;
    const size_t w = width(s.root->type);
    for (auto &c : s.root->chunks) {
        const Word first = std::max(c.start, s.start);
        const Word last = std::min(c.start + c.bytes.size()/w, s.start + s.length);
        if (first < last) {
            visit(c.bytes.data() + (first-c.start)*w, first - s.start, local, last - first);
            local += last - first;
        }
    }
    return local;
}

namespace {

template<class T> Word floating(Word op, Word x, Word y) {
    T a, b, result;
    std::memcpy(&a, &x, sizeof(T));
    std::memcpy(&b, &y, sizeof(T));
    constexpr Word nan = sizeof(T) == 4 ? 0x7fc00000 : 0x7ff8000000000000ULL;
    if (std::isnan(a) || std::isnan(b)) return nan;
    if (op == LLVOS_ACCESS_MAX || op == LLVOS_ACCESS_MIN) {
        const bool high = op == LLVOS_ACCESS_MAX;
        if (a == b) return high ? x & y : x | y;
        return (a > b) == high ? x : y;
    }
    result = op == LLVOS_ACCESS_ADD ? a+b : a*b;
    if (std::isnan(result)) return nan;
    Word bits = 0;
    std::memcpy(&bits, &result, sizeof(T));
    return bits;
}

Word combine(unsigned type, Word op, Word x, Word y) {
    if (type == LLVOS_FLOAT) return floating<float>(op, x, y);
    if (type == LLVOS_DOUBLE) return floating<double>(op, x, y);
    const Word sign = Word{1} << (type - 1);
    switch (op) {
    case LLVOS_ACCESS_ADD: return x+y;
    case LLVOS_ACCESS_MUL: return x*y;
    case LLVOS_ACCESS_SMAX: return (x ^ sign) > (y ^ sign) ? x : y;
    case LLVOS_ACCESS_SMIN: return (x ^ sign) < (y ^ sign) ? x : y;
    case LLVOS_ACCESS_UMAX: return std::max(x, y);
    case LLVOS_ACCESS_UMIN: return std::min(x, y);
    default: return y;
    }
}

Slice *allocate(Word processes, Word rank, Word ranks, Word n, Word init, Word type, Runtime *rt) {
    rt->event("alloc", {rt->nextRegion, type, n});
    if (!n || n >= (Word{1} << 63)/width(type) || processes != rt->processes ||
        rank != static_cast<Word>(rt->rank) || ranks != static_cast<Word>(rt->ranks)) {
        rt->error = "invalid allocation length";
        return nullptr;
    }
    return rt->allocateRegion(n * width(type), [&](Word &request) {
        return rt->create(n, type, init, &request);
    });
}

Slice *external(Runtime *rt, Word id) { return rt->params[id].handle; }

Slice *split(Runtime *rt, Slice *s, Word cut, Slice **second) {
    rt->event("split", {s->root->id, s->start, s->length, cut});
    ++rt->splitNumber;
    *second = nullptr;
    if (!cut || cut >= s->length) {
        rt->badOffset = cut;
        rt->badLength = s->length;
        rt->error = "split must be strictly inside the slice";
        return nullptr;
    }
    if (!rt->prepare([&] { *second = rt->view(s->root, s->start + cut, s->length - cut); }))
        rt->error = "slice allocation failed";
    s->length = cut;
    return s;
}

Slice *merge(Runtime *rt, Slice *left, Slice *right) {
    rt->event("merge", {left->root->id, left->start, left->length, right->length});
    left->length += right->length;
    rt->slices.erase(right);
    return left;
}

Word load(Runtime *rt, Slice *s, Word i) {
    rt->event("load", {s->root->id, s->start, s->length, i});
    if (i >= s->length) {
        rt->error = "entry load out of bounds";
        return 0;
    }
    const auto w = width(s->root->type);
    const Word pos = s->start + i;
    const int rank = rt->owner(s->root->length, pos);
    Byte bytes[8] = {};
    if (rank == rt->rank) std::memcpy(bytes, s->root->at(pos), w);
    rt->broadcast(bytes, w, rank);
    return read(bytes, w);
}

void release(Runtime *rt, Slice *s) {
    rt->event("release", {s->root->id});
    rt->slices.erase(s);
}
void visit(Runtime *rt, Word b) {
    rt->currentBlock = b;
    rt->splitNumber = 0;
    rt->event("block", {b});
}
uint32_t status(Runtime *rt) { return rt->error ? 1 : 0; }

Ticket *launch(Runtime *rt, Kernel kernel, Word kernelID, Word argc,
               Slice *const *handles, Word *args, const Word *modes, const Byte *reads) {
    rt->event("launch", {rt->nextTicket, kernelID});
    Slice *primary = nullptr;
    for (size_t i = 0; i < argc; ++i) {
        if (modes[i] == LLVOS_ACCESS_SCALAR) continue;
        args[i] = handles[i]->length;
        rt->event("borrow", {i, handles[i]->root->id, handles[i]->start, handles[i]->length, modes[i]});
        if (modes[i] == LLVOS_ACCESS_READ) continue;
        if (!primary) primary = handles[i];
        if (primary->length != handles[i]->length) {
            rt->error = "launch output length mismatch";
            return nullptr;
        }
    }
    const Word n = primary->length;
    const auto aligned = [primary](const Slice *s) {
        return s->start == primary->start && s->root->length == primary->root->length;
    };
    Ticket *job = nullptr;
    std::vector<Bytes> snapshots, outputs;
    std::vector<const Byte *> views;
    std::vector<size_t> localInputs;
    std::vector<Word> row, operations;
    // Complete all potentially throwing allocations on all ranks before
    // entering a data collective. No exception may unwind through JIT code.
    if (!rt->prepare([&] {
        auto t = std::make_unique<Ticket>();
        job = t.get();
        job->id = rt->nextTicket++;
        job->kernel = kernelID;
        rt->tickets.emplace(job, std::move(t));
        snapshots.resize(argc);
        views.resize(argc);
        for (size_t i = 0; i < argc; ++i) {
            const Word mode = modes[i];
            if (mode == LLVOS_ACCESS_SCALAR) continue;
            auto *s = handles[i];
            const auto bytes = s->length * width(s->root->type);
            // The decision uses only metadata shared by every rank. A
            // shorter input still needs ordinary conditional bounds checks.
            if (reads[i] == LLVOS_READ_INDEX && s->length == n && aligned(s)) {
                localInputs.push_back(i);
            } else if (n && reads[i] != LLVOS_READ_UNUSED) {
                snapshots[i].resize(bytes);
                views[i] = snapshots[i].data();
            }
            if (mode == LLVOS_ACCESS_READ) continue;
            job->targets.push_back(s);
            operations.push_back(mode);
            const auto local = localPieces(*s, [](Byte *, Word, Word, Word) {}) * width(s->root->type);
            outputs.emplace_back(aligned(s) ? local : bytes);
            if (mode != LLVOS_ACCESS_MUT || !aligned(s)) s->staged.resize(local);
        }
        row.resize(outputs.size());
    })) {
        rt->error = "kernel staging allocation failed";
        return nullptr;
    }
    for (size_t i = 0; i < argc; ++i)
        if (!snapshots[i].empty()) rt->gather(*handles[i], snapshots[i], true);
    for (size_t i = 0; i < outputs.size(); ++i) {
        auto &s = *job->targets[i];
        if (s.pending++ == 0 && operations[i] != LLVOS_ACCESS_MUT) {
            const auto w = width(s.root->type);
            localPieces(s, [&](Byte *src, Word, Word local, Word count) {
                std::memcpy(s.staged.data()+local*w, src, count*w);
            });
        }
    }

    // Each lane is evaluated once, by the owner of the first output.
    // The matching chunk holds the old values until wait, even for a
    // mutable input. Supply its actual first element and relative lane
    // instead of forming a pointer before the start of its storage.
    localPieces(*primary, [&](Byte *, Word first, Word local, Word count) {
        if (job->fault) return;
        for (size_t j : localInputs) {
            const auto *s = handles[j];
            views[j] = s->root->at(s->start + first);
            args[argc + j] = first;
        }
        for (Word i = 0; i < count; ++i) {
            const Word lane = first + i;
            Word budget = rt->limit;
            const uint32_t fault = kernel(lane, args, views.data(), row.data(), &budget);
            if (fault) {
                job->index = lane;
                job->fault = fault;
                break;
            }
            for (size_t j = 0; j < outputs.size(); ++j) {
                const auto size = width(job->targets[j]->root->type);
                const Word slot = aligned(job->targets[j]) ? local + i : lane;
                write(outputs[j].data() + slot*size, size, row[j]);
            }
        }
    });
    // Discovering a fault and reporting it are separate events. The
    // smallest failing lane wins independently of physical placement.
    MPI_Allreduce(MPI_IN_PLACE, &job->index, 1, MPI_UINT64_T, MPI_MIN, rt->comm);
    if (job->index != UINT64_MAX) {
        const int rank = rt->owner(primary->root->length, primary->start + job->index);
        MPI_Bcast(&job->fault, 1, MPI_UINT32_T, rank, rt->comm);
        return job;
    }

    for (size_t j = 0; j < outputs.size(); ++j) {
        auto &s = *job->targets[j];
        auto &values = outputs[j];
        if (!aligned(&s)) rt->gather(*primary, values, false);
        else if (operations[j] == LLVOS_ACCESS_MUT) {
            s.staged.swap(values);
            continue;
        }
        const auto w = width(s.root->type);
        localPieces(s, [&](Byte *, Word lane, Word local, Word count) {
            auto *src = values.data() + (aligned(&s) ? local : lane)*w;
            auto *dst = s.staged.data() + local*w;
            if (operations[j] == LLVOS_ACCESS_MUT) {
                std::memcpy(dst, src, count*w);
                return;
            }
            for (Word i = 0; i < count; ++i, dst += w, src += w)
                write(dst, w, combine(s.root->type, operations[j], read(dst, w), read(src, w)));
        });
    }
    return job;
}

void waitTicket(Runtime *rt, Ticket *job) {
    rt->event("wait", {job->id});
    if (job->fault) {
        rt->event("failure", {job->id, job->index, job->fault});
        rt->fault = job->fault;
        rt->failedIndex = job->index;
        rt->failedKernel = job->kernel;
        rt->error = "kernel failed at wait";
        return;
    }
    // This section cannot allocate or fail part way through a multi-output
    // commit. No rank can start publishing before all ranks report success.
    for (auto *s : job->targets) {
        if (--s->pending) continue;
        rt->event("commit", {s->root->id, s->start, s->length});
        const auto w = width(s->root->type);
        localPieces(*s, [&](Byte *dst, Word, Word local, Word count) {
            std::memcpy(dst, s->staged.data() + local*w, count*w);
        });
        Bytes().swap(s->staged);
    }
    rt->tickets.erase(job);
}

} // namespace

int Runtime::execute(Entry entry) {
    void *ops[LLVOS_CALLBACK_COUNT] = {};
    ops[LLVOS_OP_ALLOC] = reinterpret_cast<void *>(&allocate);
    ops[LLVOS_OP_EXTERNAL] = reinterpret_cast<void *>(&external);
    ops[LLVOS_OP_SPLIT] = reinterpret_cast<void *>(&split);
    ops[LLVOS_OP_MERGE] = reinterpret_cast<void *>(&merge);
    ops[LLVOS_OP_LAUNCH] = reinterpret_cast<void *>(&launch);
    ops[LLVOS_OP_WAIT] = reinterpret_cast<void *>(&waitTicket);
    ops[LLVOS_OP_LOAD] = reinterpret_cast<void *>(&load);
    ops[LLVOS_OP_RELEASE] = reinterpret_cast<void *>(&release);
    ops[LLVOS_OP_STATUS] = reinterpret_cast<void *>(&status);
    ops[LLVOS_OP_VISIT] = reinterpret_cast<void *>(&visit);
    uint32_t code = entry(this, results.data(), ops);
    if (code && !error) {
        error = "entry";
        fault = code;
    }
    event(error ? "error" : "return", {fault});
    exportArrays();
    return error ? 2 : 0;
}

std::string Runtime::message(bool detailed) const {
    if (!error) return {};
    std::string msg = error;
    if (failedIndex != UINT64_MAX)
        msg += ": output index " + std::to_string(failedIndex) + ":";
    if (fault) msg += " " + std::string(llvos_fault_message(fault));
    if (!detailed) return msg;
    if (allocation.rank >= 0) {
        msg += " on MPI rank " + std::to_string(allocation.rank) + " for region " +
               std::to_string(allocation.region) + " (" + std::to_string(allocation.bytes) + " bytes total";
        if (allocation.chunk) msg += ", requested chunk " + std::to_string(allocation.chunk) + " bytes";
        msg += ")";
    }
    if (badLength != UINT64_MAX) {
        msg += " (offset " + std::to_string(badOffset) + ", length " + std::to_string(badLength) + ")";
        if (currentBlock < splitLines.size() && splitNumber <= splitLines[currentBlock].size())
            msg += " at line " + std::to_string(splitLines[currentBlock][splitNumber - 1]);
        else
            msg += " in " + entryName + " block " + std::to_string(currentBlock) +
                   ", split " + std::to_string(splitNumber);
    }
    if (fault == LLVOS_FAULT_LIMIT && failedKernel < kernelNames.size())
        msg += " in " + kernelNames[failedKernel] + " (basic block entries per output index limited to " +
               std::to_string(limit) + ", set --kernel-limit=N)";
    return msg;
}

} // namespace llvos::cpu
