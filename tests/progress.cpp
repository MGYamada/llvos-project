// Drive the runtime's actual completion logic with two MPI ranks.
// No thread scheduling assumptions are needed to retire the requests early.
#include "Runtime.hpp"

int main(int argc, char **argv) {
    using namespace llvos;
    static_assert(inlineRange(100000, 1, 32, false));
    static_assert(!inlineRange(3000, 1, 20, true));
    static_assert(!inlineRange(1, 1, 33, false));
    Field sparse;
    const Word pids[] = {12, 0, 3, 8};
    sparse.initialize(pids, 4);
    for (auto pid : pids) sparse.at(pid) = 7 + pid;
    for (auto [pid, value] : sparse) require(value == 7 + pid, "wrong sparse PID");
    int provided;
    if (MPI_Init_thread(&argc, &argv, MPI_THREAD_FUNNELED, &provided) != MPI_SUCCESS) return 1;
    int rank, size;
    mpi(MPI_Comm_rank(MPI_COMM_WORLD, &rank));
    mpi(MPI_Comm_size(MPI_COMM_WORLD, &size));
    require(size == 2 && provided >= MPI_THREAD_FUNNELED, "expected two FUNNELED ranks");
    int peer = 1 - rank;
    for (Word type : {Word{0}, f32, f64}) for (bool blocking : {false, true}) {
        const auto datatype = type == f32 ? MPI_UINT32_T : MPI_UINT64_T;
        // Use a noncanonical signaling NaN so arithmetic or sign extension
        // during an early completion would be observable.
        const Word base = type == f32 ? UINT32_C(0xff801234) :
                          type == f64 ? UINT64_C(0xfff0000000001234) : 100;
        const Word x = base + rank;
        Pending group;
        group.capture = std::make_unique<ExchangeCapture>();
        auto &capture = *group.capture;
        capture.type = type;
        capture.receives.push_back({Word(peer), Word(rank), peer});
        capture.statuses.resize(2);
        const Word pid = rank;
        group.result->initialize(&pid, 1);
        auto &y = group.result->at(pid);
        void *receive = &y;
        const void *send = &x;
        if (type == f32) {
            capture.wire32 = {0, static_cast<uint32_t>(x)};
            receive = &capture.wire32[0];
            send = &capture.wire32[1];
        }
        group.requests.resize(2, MPI_REQUEST_NULL);
        mpi(MPI_Irecv(receive, 1, datatype, peer, 0, MPI_COMM_WORLD, &group.requests[0]));
        group.progress(false);
        require(!group.completed, "completed before send");
        mpi(MPI_Barrier(MPI_COMM_WORLD));
        mpi(MPI_Isend(send, 1, datatype, peer, 0, MPI_COMM_WORLD, &group.requests[1]));
        do group.progress(blocking); while (!group.completed);
        require(y == base + peer, "payload unavailable after first completion");
        if (type == f32) capture.wire32[0] = 0;
        // Simulate further polling during an unrelated task and the
        // eventual wait. Both must leave the original status intact.
        group.progress(false);
        group.progress(true);
        const auto &status = capture.statuses[0];
        int count;
        mpi(MPI_Get_count(&status, datatype, &count));
        require(status.MPI_SOURCE == peer && status.MPI_TAG == 0 && count == 1 &&
                y == base + peer, "lost receive status or payload");
    }
    return MPI_Finalize() != MPI_SUCCESS;
}
