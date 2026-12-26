/* Only linked into the protocol_profile fixture. Observe what reaches
 * PMPI independently of the adapter's ticket, PID and field metadata. */
#include <mpi.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static FILE *logfile;
static int rank, swap_values, change_sum, reductions;
/* The fixture has at most 14 incoming messages. Each request stays in
 * its reserved slot until completion. The ordinal is local to this rank. */
static struct {
    MPI_Request *slot;
    uint64_t *buffer;
} pending[14];
static int posted;

int MPI_Init_thread(int *argc, char ***argv, int required, int *provided) {
    int rc = PMPI_Init_thread(argc, argv, required, provided);
    if (rc != MPI_SUCCESS) return rc;
    PMPI_Comm_rank(MPI_COMM_WORLD, &rank);
    const char *dir = getenv("LLVOS_PROTOCOL_TRACE");
    char path[4096];
    if (!dir || snprintf(path, sizeof path, "%s/rank-%d.pmpi", dir, rank) >= (int)sizeof path ||
        !(logfile = fopen(path, "wx"))) PMPI_Abort(MPI_COMM_WORLD, 1);
    const char *mode = getenv("LLVOS_TEST_PROTOCOL");
    swap_values = mode && strcmp(mode, "swap") == 0;
    change_sum = mode && strcmp(mode, "sum") == 0;
    return rc;
}

int MPI_Finalize(void) {
    for (int i = 0; i < posted; ++i)
        if (pending[i].slot) PMPI_Abort(MPI_COMM_WORLD, 2);
    int rc = PMPI_Finalize();
    return fclose(logfile) ? MPI_ERR_OTHER : rc;
}

static void scalar(int count, MPI_Datatype type, MPI_Comm comm) {
    if (count != 1 || type != MPI_UINT64_T || comm != MPI_COMM_WORLD)
        PMPI_Abort(MPI_COMM_WORLD, 3);
}

int MPI_Irecv(void *buf, int count, MPI_Datatype type, int peer, int tag, MPI_Comm comm,
              MPI_Request *request) {
    scalar(count, type, comm);
    int rc = PMPI_Irecv(buf, count, type, peer, tag, comm, request);
    if (rc == MPI_SUCCESS) {
        if (posted == 14) PMPI_Abort(MPI_COMM_WORLD, 4);
        pending[posted].slot = request;
        pending[posted++].buffer = buf;
        fprintf(logfile, "irecv %d %d %d\n", peer, tag, count);
    }
    return rc;
}

int MPI_Isend(const void *buf, int count, MPI_Datatype type, int peer, int tag, MPI_Comm comm,
              MPI_Request *request) {
    scalar(count, type, comm);
    /* Exchange two contributions on the same channel. Both partials
     * and every printed result stay unchanged. Storage outlives the send. */
    static const uint64_t swap[] = {2, 0};
    uint64_t value = *(const uint64_t *)buf;
    if (swap_values && rank == 0 && peer == 1 && (value == 0 || value == 2)) {
        buf = &swap[value / 2];
        value = *(const uint64_t *)buf;
    }
    int rc = PMPI_Isend(buf, count, type, peer, tag, comm, request);
    if (rc == MPI_SUCCESS)
        fprintf(logfile, "isend %d %d %d %" PRIu64 "\n", peer, tag, count, value);
    return rc;
}

static void observe(int count, MPI_Request requests[], MPI_Status statuses[]) {
    if (statuses == MPI_STATUSES_IGNORE) PMPI_Abort(MPI_COMM_WORLD, 5);
    fprintf(logfile, "completed %d\n", count);
    for (int i = 0; i < count; ++i) {
        for (int j = 0; j < posted; ++j) {
            if (pending[j].slot != &requests[i]) continue;
            int words;
            if (PMPI_Get_count(&statuses[i], MPI_UINT64_T, &words) != MPI_SUCCESS || words != 1)
                PMPI_Abort(MPI_COMM_WORLD, 6);
            fprintf(logfile, "received %d %d %d %d %" PRIu64 "\n", j,
                    statuses[i].MPI_SOURCE, statuses[i].MPI_TAG, words, *pending[j].buffer);
            pending[j].slot = NULL;
            break;
        }
    }
}

int MPI_Waitall(int count, MPI_Request requests[], MPI_Status statuses[]) {
    int rc = PMPI_Waitall(count, requests, statuses);
    if (rc == MPI_SUCCESS) observe(count, requests, statuses);
    return rc;
}

int MPI_Testall(int count, MPI_Request requests[], int *done, MPI_Status statuses[]) {
    int rc = PMPI_Testall(count, requests, done, statuses);
    if (rc == MPI_SUCCESS && *done) observe(count, requests, statuses);
    return rc;
}

int MPI_Allreduce(const void *send, void *recv, int count, MPI_Datatype type, MPI_Op op,
                  MPI_Comm comm) {
    int rc = PMPI_Allreduce(send, recv, count, type, op, comm);
    if (rc == MPI_SUCCESS && op == MPI_SUM) {
        scalar(count, type, comm);
        fprintf(logfile, "join %" PRIu64 " %" PRIu64 "\n", *(const uint64_t *)send,
                *(const uint64_t *)recv);
    }
    return rc;
}

int MPI_Reduce(const void *send, void *recv, int count, MPI_Datatype type, MPI_Op op, int root,
               MPI_Comm comm) {
    scalar(count, type, comm);
    if (op != MPI_SUM) PMPI_Abort(MPI_COMM_WORLD, 7);
    uint64_t value = *(const uint64_t *)send;
    ++reductions;
    /* Perturb the input to a real collective whose result is never printed. */
    if (change_sum && reductions == 2 && rank == 1) {
        ++value;
        send = &value;
    }
    int rc = PMPI_Reduce(send, recv, count, type, op, root, comm);
    if (rc == MPI_SUCCESS) {
        fprintf(logfile, "reduce %d %d %" PRIu64 "\n", root, count, value);
        if (rank == root) fprintf(logfile, "root %" PRIu64 "\n", *(const uint64_t *)recv);
    }
    return rc;
}
