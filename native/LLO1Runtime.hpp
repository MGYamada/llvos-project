#pragma once
#include "llvos/llo1.h"
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>

namespace llvos::cpu {

inline constexpr auto argumentHint = "missing value for --llvos-arg. Use --llvos-arg=NAME=VALUE as one word";

using Word = uint64_t;
using Byte = unsigned char;
using Bytes = std::vector<Byte>;
using Entry = uint32_t (*)(void *, Word *, void **);
using Kernel = uint32_t (*)(Word, const Word *, const Byte *const *, Word *, Word *);

inline size_t width(unsigned type) {
    return type == LLVOS_FLOAT ? 4 : type == LLVOS_DOUBLE ? 8 : type / 8;
}

inline Word read(const Byte *p, size_t n) {
    Word v = 0;
    std::memcpy(&v, p, n);
    return v;
}

inline void write(Byte *p, size_t n, Word v) {
    std::memcpy(p, &v, n);
}

struct World {
    MPI_Comm comm;
    int rank, ranks;
    explicit World(MPI_Comm comm) : comm(comm) {
        MPI_Comm_rank(comm, &rank);
        MPI_Comm_size(comm, &ranks);
    }

    bool unanimous(bool ok) const {
        int local = ok, all = 0;
        MPI_Allreduce(&local, &all, 1, MPI_INT, MPI_MIN, comm);
        return all;
    }

    template<class F> bool prepare(F &&fn) const {
        bool ok = true;
        try { fn(); } catch (...) { ok = false; }
        return unanimous(ok);
    }

    bool same(const std::string &local) const;
    void broadcast(Byte *ptr, size_t bytes, int owner) const;
};

struct Chunk {
    Word start;
    Bytes bytes;
};

struct Storage {
    Word id, length;
    unsigned type;
    std::vector<Chunk> chunks;
    Byte *at(Word index);
};

struct Slice {
    std::shared_ptr<Storage> root;
    Word start, length;
    // Private provisional results never replace a committed chunk at launch.
    Bytes staged;
    size_t pending = 0;
};

struct Ticket {
    Word id;
    std::vector<Slice *> targets;
    Word index = UINT64_MAX;
    uint32_t fault = 0;
};

struct Parameter {
    std::string name;
    unsigned type, access;
    Word value; // Slice length or scalar bits
    bool whole;
    std::vector<Bytes> buffers;
    std::vector<llvos_part> parts;
    std::shared_ptr<Storage> root;
    Slice *handle = nullptr;
    struct Interval {
        Word start, count;
        int rank;
        Byte *local; // Null on all other ranks
    };
    std::vector<Interval> intervals;
    std::array<Byte, 32> digest{};
    Bytes display; // Only on rank 0 for --dump-arrays
};

class Trace;

using Clock = std::chrono::steady_clock;
inline double elapsed(Clock::time_point start) {
    return std::chrono::duration<double, std::milli>(Clock::now() - start).count();
}

struct Timing {
    double init = 0, read = 0, broadcast = 0, specialize = 0, bind = 0, jit = 0;
};

struct Runtime : World {
    using World::World;
    Timing timing;
    std::string entryName;
    Trace *trace = nullptr;
    Word processes = 0, limit = LLVOS_DEFAULT_LIMIT;
    Word nextTicket = 0, nextRegion = 0;
    std::vector<int> placement;
    std::vector<Parameter> params;
    std::vector<unsigned> resultTypes;
    std::vector<Word> results;
    std::unordered_map<Slice *, std::unique_ptr<Slice>> slices;
    std::unordered_map<Ticket *, std::unique_ptr<Ticket>> tickets;
    const char *error = nullptr;
    Word failedIndex = UINT64_MAX;
    uint32_t fault = 0;

    void event(const char *name, std::initializer_list<Word> args) noexcept;
    void configure(const std::string &layout, const char *placement);
    void bind(const llvos_call &call);
    void addPart(const std::string &description);
    bool importArrays(bool dump);
    void transfer(Parameter &p, bool importing);
    void exportArrays();
    int execute(Entry entry);
    std::string message() const;

    int host(Word pid) const {
        return placement.empty() ? static_cast<int>(pid % ranks) : placement[pid];
    }
    int owner(Word length, Word index) const;
    Slice *view(std::shared_ptr<Storage> root, Word start, Word length);
    Slice *create(Word length, unsigned type, Word initial);
    void gather(Slice &slice, Bytes &out, bool fromMemory);
    static Word partition(Word length, Word count, Word index);

    // The same cuts drive snapshot broadcasts and transfers to and from
    // caller partitions. All coordinates are in elements, not bytes.
    template<class F>
    void partitions(Word total, Word start, Word length, F &&visit) const {
        if (!length) return;
        const Word q = total / processes, r = total % processes;
        Word p = partition(total, processes, start);
        for (Word pos = start; pos < start + length; ++p) {
            const Word next = std::min(start + length, q*(p+1) + std::min(p+1, r));
            visit(pos, next - pos, host(p));
            pos = next;
        }
    }
};

std::string format(unsigned type, Word bits);
std::string compileSource(const std::string &bytes, const std::string &entry, const std::string &library);
int runImage(Runtime &rt, int argc, char **argv, const char *image, size_t length, const char *tool);

} // namespace llvos::cpu
