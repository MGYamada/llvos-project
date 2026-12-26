// Drive the runtime's actual completion logic with two MPI ranks.
// No thread scheduling assumptions are needed to retire the requests early.
#include "Runtime.hpp"

int main(int argc, char **argv) {
    using namespace llvos;
    int provided;
    if (MPI_Init_thread(&argc, &argv, MPI_THREAD_FUNNELED, &provided) != MPI_SUCCESS) return 1;
    int rank, size;
    mpi(MPI_Comm_rank(MPI_COMM_WORLD, &rank));
    mpi(MPI_Comm_size(MPI_COMM_WORLD, &size));
    require(size == 2 && provided >= MPI_THREAD_FUNNELED, "expected two FUNNELED ranks");
    int peer = 1 - rank;
    for (bool blocking : {false, true}) {
        const Word x = 100 + rank;
        Word y = 0;
        Pending group;
        group.capture = std::make_unique<ExchangeCapture>();
        group.capture->statuses.resize(2);
        group.requests.resize(2, MPI_REQUEST_NULL);
        mpi(MPI_Irecv(&y, 1, MPI_UINT64_T, peer, 0, MPI_COMM_WORLD, &group.requests[0]));
        group.progress(false);
        require(!group.completed, "completed before send");
        mpi(MPI_Barrier(MPI_COMM_WORLD));
        mpi(MPI_Isend(&x, 1, MPI_UINT64_T, peer, 0, MPI_COMM_WORLD, &group.requests[1]));
        do group.progress(blocking); while (!group.completed);
        // Simulate further polling during an unrelated task and the
        // eventual wait. Both must leave the original status intact.
        group.progress(false);
        group.progress(true);
        const auto &status = group.capture->statuses[0];
        int count;
        mpi(MPI_Get_count(&status, MPI_UINT64_T, &count));
        require(status.MPI_SOURCE == peer && status.MPI_TAG == 0 && count == 1 &&
                y == static_cast<Word>(100 + peer), "lost receive status or payload");
    }
    return MPI_Finalize() != MPI_SUCCESS;
}
