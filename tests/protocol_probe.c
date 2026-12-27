/* Only linked into the protocol_profile fixture. Observe what reaches
 * PMPI independently of the adapter's ticket, PID and field metadata. */
#include <mpi.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include "probe_file.h"

static FILE *logfile;
static int rank, swap_values, change_sum, reductions, floating;
/* Request slots are stable through completion, then may be reused by
 * another exchange or reduction stage. Keep a rank-local post ordinal. */
typedef struct {
    MPI_Request *slot;
    void *buffer;  /* NULL for sends. */
    MPI_Datatype type;
} Request;
static Request *pending;
static size_t posted, capacity;

static void track(MPI_Request *slot, void *buffer, MPI_Datatype type) {
    if (posted == capacity) {
        if (capacity > SIZE_MAX / sizeof(Request) / 2) PMPI_Abort(MPI_COMM_WORLD, 4);
        capacity = capacity ? 2 * capacity : 32;
        Request *next = realloc(pending, capacity * sizeof(Request));
        if (!next) PMPI_Abort(MPI_COMM_WORLD, 4);
        pending = next;
    }
    pending[posted++] = (Request){slot, buffer, type};
}

static uint64_t bits(const void *buffer, MPI_Datatype type) {
    if (type == MPI_UINT32_T) return *(const uint32_t *)buffer;
    return *(const uint64_t *)buffer;
}

int MPI_Init_thread(int *argc, char ***argv, int required, int *provided) {
    int rc = PMPI_Init_thread(argc, argv, required, provided);
    if (rc != MPI_SUCCESS) return rc;
    PMPI_Comm_rank(MPI_COMM_WORLD, &rank);
    logfile = open_profile(getenv("LLVOS_PROTOCOL_TRACE"), rank);
    if (!logfile) PMPI_Abort(MPI_COMM_WORLD, 1);
    const char *mode = getenv("LLVOS_TEST_PROTOCOL");
    swap_values = mode && strcmp(mode, "swap") == 0;
    change_sum = mode && strcmp(mode, "sum") == 0;
    floating = mode && strcmp(mode, "fp") == 0;
    return rc;
}

int MPI_Finalize(void) {
    for (size_t i = 0; i < posted; ++i)
        if (pending[i].slot) PMPI_Abort(MPI_COMM_WORLD, 2);
    free(pending);
    int rc = PMPI_Finalize();
    return fclose(logfile) ? MPI_ERR_OTHER : rc;
}

static void scalar(int count, MPI_Datatype type, MPI_Comm comm) {
    if (count != 1 || type != MPI_UINT64_T || comm != MPI_COMM_WORLD)
        PMPI_Abort(MPI_COMM_WORLD, 3);
}

/* The legacy integer profiles retain their exact spelling. FP profiles
 * include the MPI datatype width for every point-to-point operation. */
static void message(int count, MPI_Datatype type, MPI_Comm comm) {
    if (floating && type == MPI_UINT32_T && count == 1 && comm == MPI_COMM_WORLD) return;
    scalar(count, type, comm);
}

static void width(MPI_Datatype type) {
    if (floating) fprintf(logfile, " %d", type == MPI_UINT32_T ? 32 : 64);
}

int MPI_Irecv(void *buf, int count, MPI_Datatype type, int peer, int tag, MPI_Comm comm,
              MPI_Request *request) {
    message(count, type, comm);
    int rc = PMPI_Irecv(buf, count, type, peer, tag, comm, request);
    if (rc == MPI_SUCCESS) {
        track(request, buf, type);
        fprintf(logfile, "irecv %d %d %d", peer, tag, count);
        width(type);
        fputc('\n', logfile);
    }
    return rc;
}

int MPI_Isend(const void *buf, int count, MPI_Datatype type, int peer, int tag, MPI_Comm comm,
              MPI_Request *request) {
    message(count, type, comm);
    /* Exchange two contributions on the same channel. Both partials
     * and every printed result stay unchanged. Storage outlives the send. */
    static const uint64_t swap[] = {2, 0};
    uint64_t value = bits(buf, type);
    if (swap_values && rank == 0 && peer == 1 && (value == 0 || value == 2)) {
        buf = &swap[value / 2];
        value = *(const uint64_t *)buf;
    }
    int rc = PMPI_Isend(buf, count, type, peer, tag, comm, request);
    if (rc == MPI_SUCCESS) {
        if (floating) track(request, NULL, type);
        fprintf(logfile, "isend %d %d %d", peer, tag, count);
        width(type);
        fprintf(logfile, " %" PRIu64 "\n", value);
    }
    return rc;
}

static void observe(int count, MPI_Request requests[], MPI_Status statuses[], int blocking) {
    if (statuses == MPI_STATUSES_IGNORE) PMPI_Abort(MPI_COMM_WORLD, 5);
    fprintf(logfile, "completed %d", count);
    if (floating) fprintf(logfile, " %d", blocking);
    fputc('\n', logfile);
    for (int i = 0; i < count; ++i) {
        size_t j = 0;
        while (j < posted && pending[j].slot != &requests[i]) ++j;
        if (j == posted) {
            if (floating) PMPI_Abort(MPI_COMM_WORLD, 5);
            continue;  /* Integer fixture tracks only receives. */
        }
        Request r = pending[j];
        pending[j].slot = NULL;
        if (requests[i] != MPI_REQUEST_NULL) PMPI_Abort(MPI_COMM_WORLD, 5);
        if (!r.buffer) {
            fprintf(logfile, "sent %zu\n", j);
        } else {
            int words;
            if (PMPI_Get_count(&statuses[i], r.type, &words) != MPI_SUCCESS || words != 1)
                PMPI_Abort(MPI_COMM_WORLD, 6);
            fprintf(logfile, "received %zu %d %d %d", j,
                    statuses[i].MPI_SOURCE, statuses[i].MPI_TAG, words);
            width(r.type);
            fprintf(logfile, " %" PRIu64 "\n", bits(r.buffer, r.type));
        }
    }
}

int MPI_Waitall(int count, MPI_Request requests[], MPI_Status statuses[]) {
    int rc = PMPI_Waitall(count, requests, statuses);
    if (rc == MPI_SUCCESS) observe(count, requests, statuses, 1);
    return rc;
}

int MPI_Testall(int count, MPI_Request requests[], int *done, MPI_Status statuses[]) {
    int rc = PMPI_Testall(count, requests, done, statuses);
    if (rc == MPI_SUCCESS && *done) observe(count, requests, statuses, 0);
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
