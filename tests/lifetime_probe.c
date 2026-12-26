/* Test-only interposer. Follow the actual MPI handles independently of
 * LLVOS ticket IDs, including request slots retired during a CPU wait. */
#include <mpi.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static FILE *logfile;
static pthread_t owner;
static MPI_Comm domain = MPI_COMM_NULL;
static const char *mode;
static int main_checks;

static int fault(const char *name) { return mode && !strcmp(mode, name); }

static void require(int ok) {
    if (!ok) {
        fprintf(stderr, "invalid lifetime in PMPI probe\n");
        _Exit(97);
    }
}

static void active(void) {
    require(logfile && pthread_equal(owner, pthread_self()));
}

static void open_log(int rank) {
    char path[4096];
    const char *dir = getenv("LLVOS_TEST_PROFILE");
    require(dir && snprintf(path, sizeof path, "%s/rank-%d.pmpi", dir, rank) < (int)sizeof path);
    logfile = fopen(path, "wx");
    require(logfile != NULL);
    setbuf(logfile, NULL);
}

int MPI_Init_thread(int *argc, char ***argv, int required, int *provided) {
    require(!logfile && required == MPI_THREAD_FUNNELED);
    owner = pthread_self();
    mode = getenv("LLVOS_TEST_LIFETIME");
    if (fault("init-error")) {
        open_log(0); /* Single-process fault before the real call. */
        fputs("init-error\n", logfile);
        return MPI_ERR_OTHER;
    }
    int rc = PMPI_Init_thread(argc, argv, required, provided);
    if (rc != MPI_SUCCESS) return rc;
    int rank, flag, major, minor;
    require(PMPI_Comm_rank(MPI_COMM_WORLD, &rank) == MPI_SUCCESS);
    /* In the split fixture only the second host reports a false owner
     * check. The real initializing thread still performs finalization. */
    if (fault("peer-thread") && rank == 1) mode = "thread";
    open_log(rank);
    active();
    require(PMPI_Initialized(&flag) == MPI_SUCCESS && flag);
    require(PMPI_Is_thread_main(&flag) == MPI_SUCCESS && flag);
    require(PMPI_Get_version(&major, &minor) == MPI_SUCCESS);
    int level = *provided == MPI_THREAD_FUNNELED ? 1 : *provided == MPI_THREAD_SERIALIZED ? 2 :
                *provided == MPI_THREAD_MULTIPLE ? 3 : 0;
    fprintf(logfile, "init %d %d %d\n", major, minor, level);
    if (fault("insufficient-thread-level")) *provided = MPI_THREAD_SINGLE;
    return rc;
}

/* Exercise the launcher's collective version check without substituting
 * a different MPI implementation under an initialized world. */
int MPI_Get_version(int *major, int *minor) {
    int rc = PMPI_Get_version(major, minor);
    if (fault("peer-version")) {
        active();
        int rank;
        require(rc == MPI_SUCCESS && *major == 5 && *minor == 0);
        require(PMPI_Comm_rank(MPI_COMM_WORLD, &rank) == MPI_SUCCESS);
        if (rank == 1) *minor = 1;
        fprintf(logfile, "version %d %d\n", *major, *minor);
    }
    return rc;
}

int MPI_Is_thread_main(int *flag) {
    active();
    int rc = PMPI_Is_thread_main(flag);
    require(rc == MPI_SUCCESS && *flag);
    if (++main_checks == 2 && fault("thread")) *flag = 0;
    return rc;
}

int MPI_Comm_split_type(MPI_Comm comm, int type, int key, MPI_Info info, MPI_Comm *out) {
    active();
    require(domain == MPI_COMM_NULL && type == MPI_COMM_TYPE_SHARED && comm == MPI_COMM_WORLD);
    int rc = PMPI_Comm_split_type(comm, type, key, info, out);
    if (rc == MPI_SUCCESS) {
        int local, size;
        domain = *out;
        require(domain != MPI_COMM_NULL);
        require(PMPI_Comm_rank(domain, &local) == MPI_SUCCESS);
        require(PMPI_Comm_size(domain, &size) == MPI_SUCCESS);
        fprintf(logfile, "comm-open %d %d\n", local, size);
    }
    return rc;
}

/* Fixed bounds apply only to the small profile fixtures. Ordinals keep
 * recycled handles and reused vector storage distinct. */
static struct {
    MPI_Win win;
    int shared, epoch;
} windows[16];
static int created;

static void created_window(MPI_Win win, int shared, MPI_Aint bytes, int unit) {
    require(created < 16 && win != MPI_WIN_NULL);
    windows[created].win = win;
    windows[created].shared = shared;
    fprintf(logfile, "%s %d %jd %d\n", shared ? "map-open" : "rma-open",
            created++, (intmax_t)bytes, unit);
}

static int lookup(MPI_Win win) {
    active();
    require(win != MPI_WIN_NULL);
    for (int i = 0; i < created; ++i)
        if (windows[i].win == win) return i;
    require(0);
    return -1;
}

int MPI_Comm_free(MPI_Comm *comm) {
    active();
    require(*comm == domain && domain != MPI_COMM_NULL);
    for (int i = 0; i < created; ++i)
        require(!windows[i].shared || windows[i].win == MPI_WIN_NULL);
    int rc = PMPI_Comm_free(comm);
    if (rc == MPI_SUCCESS) {
        require(*comm == MPI_COMM_NULL);
        domain = *comm;
        fputs("comm-free\n", logfile);
    }
    return rc;
}

int MPI_Win_allocate_shared(MPI_Aint bytes, int unit, MPI_Info info, MPI_Comm comm,
                            void *base, MPI_Win *win) {
    active();
    require(domain != MPI_COMM_NULL && comm == domain);
    int rc = PMPI_Win_allocate_shared(bytes, unit, info, comm, base, win);
    if (rc == MPI_SUCCESS) created_window(*win, 1, bytes, unit);
    return rc;
}

int MPI_Win_create(void *base, MPI_Aint bytes, int unit, MPI_Info info, MPI_Comm comm,
                   MPI_Win *win) {
    active();
    require(comm == MPI_COMM_WORLD);
    int rc = PMPI_Win_create(base, bytes, unit, info, comm, win);
    if (rc == MPI_SUCCESS) created_window(*win, 0, bytes, unit);
    return rc;
}

int MPI_Win_lock_all(int flags, MPI_Win win) {
    int i = lookup(win);
    require(windows[i].shared && !windows[i].epoch);
    if (fault("lock-error")) return MPI_ERR_OTHER;
    int rc = PMPI_Win_lock_all(flags, win);
    if (rc == MPI_SUCCESS) {
        windows[i].epoch = 1;
        fprintf(logfile, "lock %d\n", i);
    }
    return rc;
}

int MPI_Win_sync(MPI_Win win) {
    int i = lookup(win);
    require(windows[i].shared && windows[i].epoch);
    int rc = PMPI_Win_sync(win);
    if (rc == MPI_SUCCESS) fprintf(logfile, "sync %d\n", i);
    return rc;
}

int MPI_Barrier(MPI_Comm comm) {
    active();
    require(comm == domain && comm != MPI_COMM_NULL);
    int rc = PMPI_Barrier(comm);
    if (rc == MPI_SUCCESS) fputs("barrier\n", logfile);
    return rc;
}

int MPI_Win_unlock_all(MPI_Win win) {
    int i = lookup(win);
    require(windows[i].shared && windows[i].epoch);
    int rc = PMPI_Win_unlock_all(win);
    if (rc == MPI_SUCCESS) {
        windows[i].epoch = 0;
        fprintf(logfile, "unlock %d\n", i);
    }
    return rc;
}

int MPI_Win_fence(int flags, MPI_Win win) {
    int i = lookup(win);
    require(!windows[i].shared);
    require(flags == (windows[i].epoch ? MPI_MODE_NOSUCCEED : MPI_MODE_NOPRECEDE));
    int rc = PMPI_Win_fence(flags, win);
    if (rc == MPI_SUCCESS) {
        windows[i].epoch ^= 1;
        fprintf(logfile, "%s %d\n", windows[i].epoch ? "epoch-start" : "epoch-end", i);
    }
    return rc;
}

int MPI_Win_free(MPI_Win *win) {
    int i = lookup(*win);
    require(!windows[i].epoch);
    int rc = PMPI_Win_free(win);
    if (rc == MPI_SUCCESS) {
        require(*win == MPI_WIN_NULL);
        windows[i].win = *win;
        fprintf(logfile, "%s %d\n", windows[i].shared ? "map-free" : "rma-free", i);
    }
    return rc;
}

static MPI_Request *slots[64];
static int posted;

static void request(MPI_Request *slot, int send, int peer) {
    require(posted < 64);
    for (int j = 0; j < posted; ++j) require(slots[j] != slot);
    slots[posted] = slot;
    fprintf(logfile, "request %d %d %d\n", posted++, send, peer);
}

int MPI_Irecv(void *buf, int count, MPI_Datatype type, int peer, int tag, MPI_Comm comm,
              MPI_Request *slot) {
    active();
    int rc = PMPI_Irecv(buf, count, type, peer, tag, comm, slot);
    if (rc == MPI_SUCCESS) request(slot, 0, peer);
    return rc;
}

int MPI_Isend(const void *buf, int count, MPI_Datatype type, int peer, int tag, MPI_Comm comm,
              MPI_Request *slot) {
    active();
    int rc = PMPI_Isend(buf, count, type, peer, tag, comm, slot);
    if (rc == MPI_SUCCESS) request(slot, 1, peer);
    return rc;
}

static void retire(int count, MPI_Request requests[], int blocking) {
    fprintf(logfile, "retired %d", blocking);
    for (int i = 0; i < count; ++i) {
        int j = 0;
        while (j < posted && slots[j] != &requests[i]) ++j;
        require(j < posted && requests[i] == MPI_REQUEST_NULL);
        fprintf(logfile, " %d", j);
        slots[j] = NULL;
    }
    fputc('\n', logfile);
}

int MPI_Waitall(int count, MPI_Request requests[], MPI_Status statuses[]) {
    active();
    int rc = PMPI_Waitall(count, requests, statuses);
    if (rc == MPI_SUCCESS) retire(count, requests, 1);
    return rc;
}

int MPI_Testall(int count, MPI_Request requests[], int *done, MPI_Status statuses[]) {
    active();
    int rc = PMPI_Testall(count, requests, done, statuses);
    if (rc == MPI_SUCCESS && *done) retire(count, requests, 0);
    return rc;
}

int MPI_Allreduce(const void *send, void *recv, int count, MPI_Datatype type, MPI_Op op,
                  MPI_Comm comm) {
    active();
    require(count == 1 && comm == MPI_COMM_WORLD);
    int rc = PMPI_Allreduce(send, recv, count, type, op, comm);
    if (rc == MPI_SUCCESS) {
        if (op == MPI_MIN && type == MPI_INT)
            fprintf(logfile, "vote %d %d\n", *(const int *)send, *(int *)recv);
        else {
            require(op == MPI_SUM && type == MPI_UINT64_T);
            fprintf(logfile, "sum %" PRIu64 " %" PRIu64 "\n", *(const uint64_t *)send,
                    *(uint64_t *)recv);
        }
    }
    return rc;
}

int MPI_Finalize(void) {
    active();
    int flag;
    require(PMPI_Is_thread_main(&flag) == MPI_SUCCESS && flag);
    require(domain == MPI_COMM_NULL);
    for (int i = 0; i < created; ++i) require(windows[i].win == MPI_WIN_NULL);
    for (int j = 0; j < posted; ++j) require(!slots[j]);
    fputs("finalize\n", logfile);
    int rc = PMPI_Finalize();
    require(rc == MPI_SUCCESS && PMPI_Finalized(&flag) == MPI_SUCCESS && flag);
    fputs("finalized\n", logfile);
    require(!fclose(logfile));
    logfile = NULL;
    return fault("finalize-error") ? MPI_ERR_OTHER : rc;
}

int MPI_Abort(MPI_Comm comm, int code) {
    active();
    fprintf(logfile, "abort %d\n", code);
    return PMPI_Abort(comm, code);
}
