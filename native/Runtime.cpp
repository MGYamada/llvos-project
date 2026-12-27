#include "Runtime.hpp"
#include "Memory.hpp"
#include <algorithm>
#include <chrono>
#include <cinttypes>
#include <climits>
#include <cstdio>

namespace llvos {

Pool::Pool() {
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

void Runtime::advance(Word step) {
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
        auto [it, fresh] = rt->pending.try_emplace(site);
        require(fresh, "duplicate group");
        auto &group = it->second;
        group.localMembers = count;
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
                require(group.result->emplace(pid, worker(x)).second, "duplicate logical PID");
            }
        }
    });
}

static void printField(Runtime *rt, Word site) {
    guarded([&] {
        const auto &values = *rt->fields.at(site);
        if (values.empty()) return;
        require(rt->world.stdoutOpen, "cannot write results to closed stdout");
        for (auto [pid, value] : values) {
            const int written = std::printf("rank=%d pid=%" PRIu64 " site=%" PRIu64 " result=%" PRIu64 "\n",
                                            rt->world.rank, pid, site, value);
            require(written >= 0, "failed to write result to stdout");
        }
        require(std::fflush(stdout) == 0, "failed to flush results to stdout");
    });
}

static void show(Runtime *rt, Word site) {
    ++rt->pc;
    printField(rt, site);
}

static void drop(Runtime *rt, Word step, Word site, Word reason) {
    auto field = rt->fields.find(site);
    require(field != rt->fields.end() && field->second.use_count() == 1, "field is missing or still borrowed");
    rt->fields.erase(field);
    rt->world.lifetimeTrace.event("drop", step, site, reason);
}

static void release(Runtime *rt, Word site) {
    guarded([&] {
        drop(rt, rt->pc++, site, 0);
    });
}

static void wait(Runtime *rt, Word step, Word site, Word expected, Word print) {
    guarded([&] {
        rt->advance(step);
        auto &group = rt->pending.at(site);
        const auto &life = rt->world.lifetimeTrace;
        const auto &trace = rt->world.protocolTrace;
        trace.event("wait", step, site, expected, print);
        life.event("waiting", step, site);
        if (life && !group.loan && group.jobs.empty())
            for (const auto &item : *group.result)
                life.event("job-done", step, site, item.first);
        for (auto &[pid, job] : group.jobs) {
            group.result->emplace(pid, rt->complete(job, step));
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
                int count = 0;
                mpi(MPI_Get_count(&status, MPI_UINT64_T, &count));
                trace.event("received", step, site, group.source, obs.direction, slot.source,
                            slot.destination, status.MPI_SOURCE, status.MPI_TAG, count,
                            group.result->at(slot.destination), obs.issued);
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
        if (trace)
            for (const auto &[pid, value] : *rt->fields.at(site))
                trace.event("published", step, site, pid, value);
        if (group.loan) {
            const auto &source = rt->fields.at(group.source);
            require(source == group.loan, "exchange read loan changed source");
            group.loan.reset();
            if (life) life.event("read-return", step, site, group.source, source.use_count() - 1);
        }
        rt->pending.erase(site);
        life.event("waited", step, site);
        if (print) {
            printField(rt, site);
            drop(rt, step, site, 1);
        }
    });
}

static void exchange(Runtime *rt, Word step, Word site, Word src, Word direction,
                     const Word *table, Word count) {
    guarded([&] {
        require(count <= INT_MAX / 2, "MPI request count exceeds the native limit");
        require(direction <= 5 && (table || !count), "invalid exchange descriptor");
        rt->advance(step);
        require(rt->pending.try_emplace(site).second, "duplicate exchange");
        auto &group = rt->pending.at(site);
        const auto &life = rt->world.lifetimeTrace;
        const auto &trace = rt->world.protocolTrace;
        if (trace) {
            trace.event("exchange", step, site, src, direction, count);
            group.capture = std::make_unique<ExchangeCapture>();
            group.capture->issued = step;
            group.capture->direction = direction;
        }
        group.source = src;
        group.loan = rt->fields.at(src);
        if (life) life.event("read-loan", step, site, src, group.loan.use_count() - 1);
        group.requests.reserve(2 * count);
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
                require(group.result->emplace(row[0], 0).second, "duplicate boundary destination");
                trace.event("boundary", step, site, src, direction, row[0], 0);
            } else if (row[3] == local) {
                auto [it, ok] = group.result->emplace(row[0], group.loan->at(row[1]));
                require(ok, "duplicate exchange destination");
                trace.event("copy", step, site, src, direction, row[1], row[0], it->second);
            } else receives.push_back(row);
            if (row[2] == absent) {
                require(direction >= 2 && row[4] == local, "invalid missing output");
                trace.event("no-send", step, site, src, direction, row[0]);
            } else if (row[4] != local) sends.push_back(row);
        }
        std::sort(receives.begin(), receives.end(), [](auto a, auto b) { return a[1] < b[1]; });
        for (const auto row : receives) {
            auto [it, ok] = group.result->emplace(row[0], 0);
            require(ok, "duplicate exchange destination");
            const int peer = static_cast<int>(row[3]);
            group.requests.push_back(MPI_REQUEST_NULL);
            mpi(MPI_Irecv(&it->second, words, MPI_UINT64_T, peer, tag,
                          MPI_COMM_WORLD, &group.requests.back()));
            life.event("request", step, site, group.requests.size() - 1, 0, peer);
            if (trace) {
                group.capture->receives.push_back({row[1], row[0]});
                trace.event("irecv", step, site, src, direction, row[1], row[0], peer, tag, words);
            }
        }
        // Match Protocol.Plan.fifo even if a placement enumerates a fiber
        // in an order other than increasing PID.
        std::sort(sends.begin(), sends.end(), [](auto a, auto b) { return a[0] < b[0]; });
        for (const auto row : sends) {
            const int peer = static_cast<int>(row[4]);
            const Word *buffer = &group.loan->at(row[0]);
            const Word snapshot = trace ? *buffer : 0;
            group.requests.push_back(MPI_REQUEST_NULL);
            mpi(MPI_Isend(buffer, words, MPI_UINT64_T, peer, tag,
                          MPI_COMM_WORLD, &group.requests.back()));
            life.event("request", step, site, group.requests.size() - 1, 1, peer);
            trace.event("isend", step, site, src, direction, row[0], row[2], peer, tag, words, snapshot);
        }
        if (trace) group.capture->statuses.resize(group.requests.size());
    });
}

static void fieldAdd(Runtime *rt, Word step, Word dest, Word left, Word right) {
    guarded([&] {
        rt->advance(step);
        rt->world.lifetimeTrace.event("field-add", step, dest, left, right);
        const auto &a = *rt->fields.at(left);
        const auto &b = *rt->fields.at(right);
        require(a.size() == b.size(), "field.add membership mismatch");
        auto field = std::make_shared<Field>();
        auto y = b.begin();
        for (const auto &[pid, x] : a) {
            require(pid == y->first, "field.add PID mismatch");
            field->emplace_hint(field->end(), pid, x + y->second);
            ++y;
        }
        rt->publish(step, dest, std::move(field));
        const auto &trace = rt->world.protocolTrace;
        if (trace)
            for (const auto &[pid, value] : *rt->fields.at(dest))
                trace.event("published", step, dest, pid, value);
    });
}

static void reduce(Runtime *rt, Word step, Word dest, Word src, Word root) {
    guarded([&] {
        rt->advance(step);
        require(root < static_cast<Word>(rt->world.size), "invalid reduction root");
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
        if (rt->world.rank == static_cast<int>(root)) field->emplace(0, total);
        rt->publish(step, dest, std::move(field));
        if (trace)
            for (const auto &[pid, value] : *rt->fields.at(dest))
                trace.event("root", step, dest, pid, value);
    });
}

static void memoryOp(Runtime *rt, Word step, const Word *args, Word size, Worker worker) {
    guarded([&] {
        rt->advance(step);
        if (args && size >= 2) rt->world.protocolTrace.event("memory", step, args[1], args[0]);
        rt->memory->execute(step, args, size, worker);
    });
}

void Runtime::execute(Entry entry) {
    entry(this, spawn, wait, exchange, reduce, show, release, memoryOp, fieldAdd);
    const auto &life = world.lifetimeTrace;
    life.event("drain", 0, 0, pending.size(), memory->taskCount(), memory->windowCount(),
               memory->arenaCount(), fields.size());
    require(pending.empty() && memory->empty(), "resources still live at shutdown");
    while (!fields.empty()) drop(this, pc, fields.begin()->first, 2);
    const auto joined = pool.join();
    life.event("joined", 0, 0, joined, fields.size());
}

} // namespace llvos
