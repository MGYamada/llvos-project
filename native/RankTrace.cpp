#include "RankTrace.hpp"
#include "LLVOSABI.h"

#include <cerrno>
#include <cinttypes>
#include <fcntl.h>
#include <stdexcept>
#include <system_error>
#include <unistd.h>
#include <vector>

namespace llvos {

RankTrace::~RankTrace() {
    if (stream) std::fclose(stream); // No end marker for an incomplete run.
}

void RankTrace::open(Kind kind, const char *directory, int size, int rank, uint64_t run,
                     const std::string &domains, const char *image) {
    const char *suffix = kind == Kind::window ? ".llvtrace" :
                         kind == Kind::protocol ? ".llvproto" :
                         kind == Kind::lifetime ? ".llvlife" : ".llvhost";
    const char *header = kind == Kind::window ? "LLVOS_WINDOW_TRACE" :
                         kind == Kind::protocol ? "LLVOS_PROTOCOL_TRACE" :
                         kind == Kind::lifetime ? "LLVOS_LIFETIME_TRACE" : "LLVOS_HOST_TRACE";
    const std::string path = std::string(directory) + "/rank-" + std::to_string(rank)
                             + suffix;
    // A trace contains application data. Never replace a previous run or
    // follow an existing output file. Only this process writes this rank.
    int fd = ::open(path.c_str(), O_WRONLY | O_CREAT | O_EXCL, 0600);
    if (fd < 0) throw std::system_error(errno, std::generic_category(), path);
    stream = ::fdopen(fd, "w");
    if (!stream) {
        const int code = errno;
        ::close(fd);
        throw std::system_error(code, std::generic_category(), path);
    }
    if (std::fprintf(stream, "%s " LLVOS_TRACE_HEADER " %d %d %" PRIu64 "\n%s\n%s\n",
                     header,
                     size, rank, run, domains.c_str(), image) < 0 || std::fflush(stream) != 0) {
        std::fclose(stream);
        stream = nullptr;
        throw std::runtime_error("cannot write rank trace header");
    }
}

void RankTrace::write(const char *kind, const uint64_t *values, size_t count) const {
    std::fputs(kind, stream);
    for (size_t i = 0; i < count; ++i) std::fprintf(stream, " %" PRIu64, values[i]);
    std::fputc('\n', stream);
    if (std::ferror(stream)) throw std::runtime_error("rank trace write failed");
}

void RankTrace::task(uint64_t step, uint64_t id, uint64_t region, uint64_t reads) const {
    if (!stream) return;
    std::vector<uint64_t> words{step, id, region};
    for (uint64_t i = 1; i <= reads; ++i) words.push_back(id - i);
    write("task", words.data(), words.size());
}

void RankTrace::data(uint64_t step, uint64_t handle, const uint64_t *words, uint64_t count) const {
    if (!stream) return;
    std::fprintf(stream, "data %" PRIu64 " %" PRIu64, step, handle);
    write("", words, count);
}

// Use the same unsigned-word parser for arbitrary MPI and OS text. A name
// containing whitespace or a newline must never introduce another event.
void RankTrace::text(const char *kind, const std::string &value) const {
    if (!stream) return;
    std::vector<uint64_t> words{0, 0};
    for (unsigned char byte : value) words.push_back(byte);
    write(kind, words.data(), words.size());
}

bool RankTrace::finish() {
    if (!stream) return true;
    bool ok = !std::ferror(stream) && std::fputs("end\n", stream) >= 0;
    if (std::fclose(stream) != 0) ok = false;
    stream = nullptr;
    return ok;
}

} // namespace llvos
