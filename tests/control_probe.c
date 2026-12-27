/* Only linked into subgroup.llo. Withhold rank 0's receive until the
 * two non-participants have finished all user operations. No timers or
 * assumptions about eager buffers, scheduling or MPI launcher output. */
#include <mpi.h>
#include <stdio.h>

enum { notify_tag = 5, independent_done = 81 };

int MPI_Recv(void *buf, int count, MPI_Datatype type, int src, int tag,
             MPI_Comm comm, MPI_Status *status) {
    if (tag == notify_tag && src == 3) {
        for (int r = 1; r <= 2; r++) {
            int rc = PMPI_Recv(NULL, 0, MPI_BYTE, r, independent_done, comm, MPI_STATUS_IGNORE);
            if (rc != MPI_SUCCESS) return rc;
        }
        fprintf(stderr, "independent ranks finished before receipt\n");
    }
    return PMPI_Recv(buf, count, type, src, tag, comm, status);
}

int MPI_Finalize(void) {
    int rank;
    PMPI_Comm_rank(MPI_COMM_WORLD, &rank);
    if (rank == 1 || rank == 2)
        PMPI_Send(NULL, 0, MPI_BYTE, 0, independent_done, MPI_COMM_WORLD);
    return PMPI_Finalize();
}
