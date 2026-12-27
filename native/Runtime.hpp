#pragma once

#include "RankTrace.hpp"

#include <mpi.h>
#if MPI_VERSION != 5 || MPI_SUBVERSION != 0
#error "LLVOS requires exactly MPI 5.0"
#endif

#include <condition_variable>
#include <cstdint>
#include <future>
#include <map>
#include <memory>
#include <mutex>
#include <queue>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

namespace llvos {

using Word = uint64_t;
using Worker = Word (*)(Word);
using RangeWorker = void (*)(Word *, const Word *, Word, Word, Word);
Word fieldOp(Word x, Word y, Word type, Word op);
using Field = std::map<Word, Word>;
constexpr Word f32 = 1, f64 = 2;

[[noreturn]] void fatal(const char *reason);
void mpi(int error);
void require(bool condition, const char *reason);
int receivedOne(const MPI_Status &status, MPI_Datatype type, int peer, int tag);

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
    std::string discoverShared(bool hostLimit);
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
    Word argumentSite = UINT64_MAX, argument = 0;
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
using Entry = void (*)(
    Runtime *,
    void (*)(Runtime *, Word, Word, Worker, const Word *, Word, Word, Word, Word),
    void (*)(Runtime *, Word, Word, Word, Word, Word),
    void (*)(Runtime *, Word, Word, Word, Word, const Word *, Word, Word),
    void (*)(Runtime *, Word, Word, Word, Word, Word, const Word *, Word),
    void (*)(Runtime *, Word, Word),
    void (*)(Runtime *, Word),
    void (*)(Runtime *, Word, const Word *, Word, Worker, RangeWorker),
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
