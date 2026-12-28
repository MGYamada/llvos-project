#include "Command.hpp"
#include "Detection.hpp"
#include <algorithm>
#include <array>
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <stdexcept>
#include <sys/stat.h>
#include <unistd.h>

using namespace llvos::cli;

namespace {

// Scan regular files with bounded memory. Retain the longest marker at
// the boundary of two reads. Never consume stdin or a named pipe here.
bool candidate(const std::string &file) {
    struct stat st;
    if (stat(file.c_str(), &st) != 0 || !S_ISREG(st.st_mode)) return false;
    const int fd = open(file.c_str(), O_RDONLY | O_CLOEXEC | O_NONBLOCK);
    if (fd < 0) return false;
    constexpr size_t overlap = std::max(sizeof(llvos::programName), sizeof(llvos::programSection));
    std::array<char, 65536 + overlap> buffer;
    size_t kept = 0;
    bool found = false, binary = false;
    for (;;) {
        const auto n = read(fd, buffer.data() + kept, buffer.size() - kept);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) break;
        const std::string_view bytes(buffer.data(), kept + n);
        if (!kept) binary = llvos::bitcodeMagic(bytes);
        if (llvos::mightBeModule(bytes) || (!binary && llvos::mightBeSource(bytes))) {
            found = true;
            break;
        }
        kept = std::min(overlap, bytes.size());
        std::memmove(buffer.data(), buffer.data() + bytes.size() - kept, kept);
    }
    close(fd);
    return found;
}

} // namespace

int main(int argc, char **argv) {
    Args args(argv, argv + argc);
    const std::string tool = fs::path(args.front()).filename().string();
    try {
        if (tool == "llvos") {
            setenv("LLVOS_LINK_CONFIG", LLVOS_LINK_CONFIG, 0);
            execute(LLVOS_CLI, std::move(args));
        }
        if (tool == "llvm-dis") stock(std::move(args), tool);
        if (tool != "llvm-as" && tool != "opt" && tool != "lli")
            throw std::runtime_error("unknown tool");
        const auto opts = options(args, tool);
        if (opts.passthrough && !opts.broadcast && !opts.perRank) stock(std::move(args), tool);
        const std::string file = opts.input ? args[opts.input] : "-";
        // Explicit modes can enter MPI before any process touches the input.
        if (opts.broadcast || opts.perRank) launch(opts, file);
        if (file == "-" ? isatty(STDIN_FILENO) : !candidate(file))
            stock(std::move(args), tool);
        // Only an ambiguous file or a pipe needs the linked LLVM and
        // Lean readers. Preserve argv[0], program arguments and stdin.
        execute(driver().parent_path() / "llvos-tool", std::move(args));
    } catch (const std::exception &e) {
        std::fprintf(stderr, "%s: %s\n", tool.c_str(), e.what());
        return 1;
    }
}
