/* Test executable only. Observe arguments crossing the MPI profiling
 * interface without using the runtime's event writer or LLVM descriptors. */
#include <mpi.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

static FILE *logfile;
static int swap_partials;

int MPI_Init_thread(int *argc, char ***argv, int required, int *provided) {
    int rc = PMPI_Init_thread(argc, argv, required, provided);
    if (rc != MPI_SUCCESS) return rc;
    int rank;
    PMPI_Comm_rank(MPI_COMM_WORLD, &rank);
    const char *dir = getenv("LLVOS_WINDOW_TRACE");
    char path[4096];
    if (!dir || snprintf(path, sizeof path, "%s/rank-%d.pmpi", dir, rank) >= (int)sizeof path ||
            !(logfile = fopen(path, "wx"))) PMPI_Abort(MPI_COMM_WORLD, 1);
    swap_partials = getenv("LLVOS_TEST_SWAP") != NULL;
    return rc;
}

int MPI_Finalize(void) {
    int rc = PMPI_Finalize();
    if (fclose(logfile)) return MPI_ERR_OTHER;
    return rc;
}

/* Subdivide a real shared domain to exercise mixed routes on one host.
 * Keep the same ordering key as the runtime. */
int MPI_Comm_split_type(MPI_Comm comm, int type, int key, MPI_Info info, MPI_Comm *out) {
    if (type != MPI_COMM_TYPE_SHARED || !getenv("LLVOS_TEST_SPLIT"))
        return PMPI_Comm_split_type(comm, type, key, info, out);
    MPI_Comm local;
    int rc = PMPI_Comm_split_type(comm, type, key, info, &local);
    if (rc != MPI_SUCCESS) return rc;
    int rank;
    PMPI_Comm_rank(comm, &rank);
    rc = PMPI_Comm_split(local, rank % 2, key, out);
    PMPI_Comm_free(&local);
    return rc;
}

static void message(const char *kind, const void *buf, int count, MPI_Datatype type,
                    int peer, int tag, MPI_Comm comm) {
    if (type != MPI_UINT64_T || comm != MPI_COMM_WORLD) PMPI_Abort(MPI_COMM_WORLD, 2);
    fprintf(logfile, "%s %d %d %d\n", kind, peer, tag, count);
    fprintf(logfile, "data");
    for (int i = 0; i < count; ++i) fprintf(logfile, " %" PRIu64, ((const uint64_t *)buf)[i]);
    fprintf(logfile, "\n");
}

int MPI_Send(const void *buf, int count, MPI_Datatype type, int dest, int tag, MPI_Comm comm) {
    /* In the three-rank fixture, exchange the two different partials bound
     * for rank zero. Every final word stays the same. */
    uint64_t replacement;
    if (swap_partials && tag == 2 && count == 1 && type == MPI_UINT64_T && dest == 0) {
        replacement = 3 - *(const uint64_t *)buf;
        buf = &replacement;
    }
    int rc = PMPI_Send(buf, count, type, dest, tag, comm);
    if (rc == MPI_SUCCESS) message("send", buf, count, type, dest, tag, comm);
    return rc;
}

int MPI_Recv(void *buf, int count, MPI_Datatype type, int src, int tag, MPI_Comm comm,
             MPI_Status *status) {
    MPI_Status actual;
    if (status == MPI_STATUS_IGNORE) status = &actual;
    int rc = PMPI_Recv(buf, count, type, src, tag, comm, status);
    if (rc == MPI_SUCCESS) {
        int n;
        PMPI_Get_count(status, type, &n);
        message("recv", buf, n, type, status->MPI_SOURCE, status->MPI_TAG, comm);
    }
    return rc;
}

int MPI_Allreduce(const void *send, void *recv, int count, MPI_Datatype type, MPI_Op op,
                  MPI_Comm comm) {
    int rc = PMPI_Allreduce(send, recv, count, type, op, comm);
    if (rc == MPI_SUCCESS && op == MPI_SUM) {
        if (type != MPI_UINT64_T || count != 1 || comm != MPI_COMM_WORLD)
            PMPI_Abort(MPI_COMM_WORLD, 3);
        fprintf(logfile, "ack %" PRIu64 " %" PRIu64 "\n",
                *(const uint64_t *)send, *(const uint64_t *)recv);
    }
    return rc;
}

int MPI_Win_create(void *base, MPI_Aint size, int unit, MPI_Info info, MPI_Comm comm,
                   MPI_Win *win) {
    int rc = PMPI_Win_create(base, size, unit, info, comm, win);
    if (rc == MPI_SUCCESS) fprintf(logfile, "create %" PRIdMAX " %d\n", (intmax_t)size, unit);
    return rc;
}

int MPI_Win_fence(int flags, MPI_Win win) {
    int rc = PMPI_Win_fence(flags, win);
    if (rc == MPI_SUCCESS)
        fprintf(logfile, "%s\n", flags == MPI_MODE_NOPRECEDE ? "fence-open" :
                flags == MPI_MODE_NOSUCCEED ? "fence-close" : "unexpected-fence");
    return rc;
}

static void rma(const char *kind, int len, MPI_Datatype src, int rank, MPI_Aint disp,
                int target_len, MPI_Datatype dst) {
    if (len != target_len || src != MPI_UINT64_T || dst != MPI_UINT64_T)
        PMPI_Abort(MPI_COMM_WORLD, 4);
    fprintf(logfile, "%s %d %" PRIdMAX " %d\n", kind, rank, (intmax_t)disp, len);
}

int MPI_Get(void *p, int len, MPI_Datatype src, int rank, MPI_Aint disp,
            int target_len, MPI_Datatype dst, MPI_Win win) {
    int rc = PMPI_Get(p, len, src, rank, disp, target_len, dst, win);
    if (rc == MPI_SUCCESS) rma("get", len, src, rank, disp, target_len, dst);
    return rc;
}

int MPI_Put(const void *p, int len, MPI_Datatype src, int rank, MPI_Aint disp,
            int target_len, MPI_Datatype dst, MPI_Win win) {
    /* Keep the sum and all MPI control arguments unchanged. The static
     * buffer remains live through the closing fence. */
    static const uint64_t changed[] = {4, 6, 5};
    if (getenv("LLVOS_TEST_PUT") && rank == 0 && len == 3 && src == MPI_UINT64_T)
        p = changed;
    int rc = PMPI_Put(p, len, src, rank, disp, target_len, dst, win);
    if (rc == MPI_SUCCESS) rma("put", len, src, rank, disp, target_len, dst);
    return rc;
}

int MPI_Win_free(MPI_Win *win) {
    int rc = PMPI_Win_free(win);
    if (rc == MPI_SUCCESS) fprintf(logfile, "free\n");
    return rc;
}

int MPI_Win_sync(MPI_Win win) {
    int rc = PMPI_Win_sync(win);
    if (rc == MPI_SUCCESS) fprintf(logfile, "sync\n");
    return rc;
}

int MPI_Barrier(MPI_Comm comm) {
    int rc = PMPI_Barrier(comm);
    if (rc == MPI_SUCCESS) fprintf(logfile, "barrier\n");
    return rc;
}

int MPI_Win_shared_query(MPI_Win win, int rank, MPI_Aint *size, int *unit, void *base) {
    int rc = PMPI_Win_shared_query(win, rank, size, unit, base);
    if (rc == MPI_SUCCESS)
        fprintf(logfile, "query %d %" PRIdMAX " %d\n", rank, (intmax_t)*size, *unit);
    return rc;
}
