#pragma once

#include "RankTrace.hpp"
#include "LLVOSABI.h"

#include <mpi.h>
#if MPI_VERSION != 5 || MPI_SUBVERSION != 0
#error "LLVOS requires exactly MPI 5.0"
#endif

#include <algorithm>
#include <condition_variable>
#include <cstdint>
#include <future>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <queue>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

namespace llvos {

using Word = uint64_t;
using Worker = Word (*)(Word);
// The final arguments carry local input bases and the packed offset.
// The logical index may differ from that offset under any placement.
using EdgeWorker = void (*)(Word *, Word, Word, Word, Word, const Word *const *, Word);
using RangeWorker = void (*)(Word *, const Word *, Word, Word, Word, const Word *const *, Word);
Word fieldOp(Word x, Word y, Word type, Word op);

constexpr Word f32 = LLVOS_TYPE_F32, f64 = LLVOS_TYPE_F64;
// Reduction descriptors 0..2 denote sum, 3..5 denote maximum.
constexpr Word maximumBase = LLVOS_MAXIMUM_BASE;
Word maximumWord(Word x, Word y, Word type);

[[noreturn]] void fatal(const char *reason);
void mpi(int error);
void require(bool condition, const char *reason);
int receivedOne(const MPI_Status &status, MPI_Datatype type, int peer, int tag);

// Fix membership before posting MPI operations. The records stay in PID
// order for tracing, and no insertion can invalidate a live wire address.
class Field {
    using Row = std::pair<Word, Word>;
    std::vector<Row> rows;
public:
    void initialize(const Word *pids, Word count, Word stride = 1, Word value = 0) {
        require(rows.empty(), "field already initialized");
        rows.reserve(count);
        bool ordered = true;
        for (Word i = 0; i < count; ++i) {
            const Word pid = pids[stride * i];
            if (i && rows.back().first >= pid) ordered = false;
            rows.emplace_back(pid, value);
        }
        if (!ordered) {
            std::sort(rows.begin(), rows.end());
            for (size_t i = 1; i < rows.size(); ++i)
                require(rows[i-1].first != rows[i].first, "duplicate logical PID");
        }
    }
    size_t indexOf(Word pid) const {
        if (!rows.empty()) {
            const Word index = pid - rows.front().first;
            if (index < rows.size() && rows[index].first == pid) return index;
        }
        auto it = std::lower_bound(rows.begin(), rows.end(), pid,
            [](const Row &row, Word p) { return row.first < p; });
        require(it != rows.end() && it->first == pid, "missing field PID");
        return it - rows.begin();
    }
    const Word &at(Word pid) const { return rows[indexOf(pid)].second; }
    Word &at(Word pid) { return rows[indexOf(pid)].second; }
    auto begin() const { return rows.begin(); }
    auto end() const { return rows.end(); }
    bool empty() const { return rows.empty(); }
    size_t size() const { return rows.size(); }

    // Compact the private reduction copy once per stage.
    void retire(Word stride, size_t expected) {
        auto keep = std::remove_if(rows.begin(), rows.end(),
            [stride](const Row &row) { return (row.first & stride) != 0; });
        require(static_cast<size_t>(rows.end() - keep) == expected, "missing reduction input");
        rows.erase(keep, rows.end());
    }
    void combine(const Field &a, const Field &b, Word type, Word op) {
        require(a.size() == b.size(), "field membership mismatch");
        rows.reserve(a.size());
        for (size_t i = 0; i < a.size(); ++i) {
            auto [pid, x] = a.rows[i];
            auto [other, y] = b.rows[i];
            require(pid == other, "field PID mismatch");
            rows.emplace_back(pid, fieldOp(x, y, type, op));
        }
    }
};

// A vectorized range can do more work than a pool handoff costs. Keep
// the smaller latency bound while another ticket may require progress.
constexpr bool inlineRange(Word words, Word spans, Word instructions, bool pending) {
    const Word budget = pending ? 65536 : (Word{1} << 22);
    return spans <= 64 && instructions <= 32 && words <= budget / (instructions + 3);
}

struct World {
    int rank = 0;
    int size = 0;
    bool trace = false;
    bool stdoutOpen = true;
    bool boundedHost = false;
    RankTrace windowTrace;
    RankTrace protocolTrace;
    RankTrace lifetimeTrace;
    RankTrace hostTrace;
    MPI_Comm shared = MPI_COMM_NULL;
    std::map<int, int> sharedRanks;
    std::string discoverShared(bool hostLimit, bool usesShared);
    void releaseShared();
};

// Only the initializing thread calls MPI. The pool executes pure JIT workers
// and disjoint writes. A future remains live until the corresponding wait.
class Pool {
    std::mutex mutex;
    std::condition_variable ready;
    std::queue<std::packaged_task<Word()>> queue;
    std::vector<std::thread> workers;
    bool stopped = false;
    void run();
public:
    Pool();
    ~Pool();
    size_t size() const { return workers.size(); }
    size_t join();
    std::future<Word> submit(std::packaged_task<Word()> job);
};

// Receive requests precede send requests in each exchange. Preserve their
// status on the first successful completion, even during a different wait.
// FP exchanges also keep this state without tracing for wire validation.
struct ExchangeCapture {
    struct Slot { Word source, destination; int peer; };
    Word issued = 0, direction = 0, type = 0;
    std::vector<Slot> receives;
    std::vector<MPI_Status> statuses;
    // One stable uint32_t per f32 request, in MPI request order.
    std::vector<uint32_t> wire32;
};

struct Pending {
    Word localMembers = 0; // Projected spawn count, including empty groups.
    std::map<Word, std::future<Word>> jobs;
    std::shared_ptr<Field> result = std::make_shared<Field>();
    std::shared_ptr<const Field> loan;
    Word source = 0; // Set with the read loan, also used at its return.
    std::vector<MPI_Request> requests;
    std::unique_ptr<ExchangeCapture> capture;
    bool completed = false;
    void progress(bool blocking);
};

class Memory;
struct Runtime;
struct Control {
    bool active = false;
    Word next = 0;
    Word replica = 0;
    Word argumentSite = UINT64_MAX;
    std::vector<Word> arguments;
    struct ReadRange {
        Word slot, offset, count, shortLimit;
    };
    std::optional<ReadRange> readRange;
    std::map<Word, Word> visits;
    bool rejected = false;
    std::vector<Word> sites;
    std::map<Word, Word> rounds;
    struct Buffer {
        Word generation;
        std::vector<Word> cells;
    };
    std::map<Word, Buffer> buffers;
    Word nextLocal = 0;
    Word lookup(Word slot) const;
    Word issue(Word slot);
    Word resolve(Word slot, Word literal);
    Word scratch(const World &, Word step, Word op, Word slot, Word offset, Word value);
    void translate(std::vector<Word> &words);
    Word choose(const World &, Word step, bool decide, Word id, Word value,
                const Word *members, Word count);
};

using ControlFn = Word (*)(Runtime *, Word, Word, Word, const Word *, Word);
using Entry = Word (*)(
    Word (*)(Word, const Word *, Word),
    Runtime *,
    void (*)(Runtime *, Word, Word, Worker, const Word *, Word, Word, Word, Word),
    void (*)(Runtime *, Word, Word, Word, Word, Word),
    void (*)(Runtime *, Word, Word, Word, Word, const Word *, Word, Word),
    void (*)(Runtime *, Word, Word, Word, Word, Word, const Word *, Word),
    void (*)(Runtime *, Word, Word),
    void (*)(Runtime *, Word),
    void (*)(Runtime *, Word, const Word *, Word, EdgeWorker, RangeWorker),
    void (*)(Runtime *, Word, Word, Word, Word, Word, Word),
    void (*)(Runtime *, Word, Word, Word, Word, Word, const Word *, Word),
    ControlFn);

struct Runtime {
    const World &world;
    Pool pool;
    std::map<Word, Pending> pending;
    std::map<Word, std::shared_ptr<Field>> fields;
    std::unique_ptr<Memory> memory;
    Control flow;
    // High-level callbacks without a step argument use the next numeric
    // position. A spawn advances once for the whole local group.
    Word pc = 0;

    explicit Runtime(const World &world);
    ~Runtime();
    void execute(Entry entry);
    void advance(Word &step);
    void progress(Word step, Word site, Pending &group, bool blocking);
    Word complete(std::future<Word> &job, Word step);
    void publish(Word step, Word site, std::shared_ptr<Field> values);
};

} // namespace llvos
