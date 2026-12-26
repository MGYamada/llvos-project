#include "Runtime.hpp"
#include <cstdio>
#include <cstdlib>

namespace llvos {

[[noreturn]] void fatal(const char *reason) {
    std::fprintf(stderr, "LLVOS fatal: %s\n", reason);
    std::fflush(stderr);
    MPI_Abort(MPI_COMM_WORLD, 1);
    std::abort();
}

void require(bool condition, const char *reason) {
    if (!condition) fatal(reason);
}

void mpi(int error) {
    if (error == MPI_SUCCESS) return;
    char text[MPI_MAX_ERROR_STRING + 1] = {};
    int length = 0;
    MPI_Error_string(error, text, &length);
    fatal(text);
}

void Pending::progress(bool blocking) {
    if (requests.empty() || completed) return;
    auto *out = capture ? capture->statuses.data() : MPI_STATUSES_IGNORE;
    const int count = static_cast<int>(requests.size());
    if (blocking) {
        mpi(MPI_Waitall(count, requests.data(), out));
        completed = true;
    } else {
        int done = 0;
        mpi(MPI_Testall(count, requests.data(), &done, out));
        completed = done != 0;
    }
    // A successful MPI_Testall retires the requests. A second completion
    // on the null requests would overwrite the original receive statuses.
}

} // namespace llvos
