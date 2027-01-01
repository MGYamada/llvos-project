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

// Compatibility aliases leave LLVM's help and version output untouched.
bool information(const Args &args, const std::string &command, const std::string &tool) {
    if (args.size() != 2 || (command == tool && command != "llvos-link")) return false;
    const auto &arg = args[1];
    if (tool == "opt" && (arg == "--print-passes" || arg == "-print-passes")) {
        // Keep LLVM's list on stdout so callers can still parse it.
        std::fputs("llvos-opt: The LLVM pass list applies to ordinary IR. For distributed programs, "
                   "use -O0, -O1, -O2, -O3, -Os, -Oz or -passes=instcombine,simplifycfg for rank-local JIT optimization, "
                   "or -passes=verify to check the program.\n", stderr);
        return false;
    }
    const bool version = arg == "--version" || arg == "-version";
    if (!version && arg != "--help" && arg != "-help" && arg != "-h") return false;
    std::printf("LLVOS %s (%s, LLVM %s)\n", LLVOS_VERSION, command.c_str(), LLVOS_LLVM_VERSION);
    if (version) return true;
    if (tool == "llvos-link")
        std::puts("Usage: llvos-link ENTRY.llo LIBRARY.{ll,bc}... -o OUTPUT\n"
                  "Resolve LLVM workers for one distributed entry and verify the linked program.");
    else if (tool == "llvm-as")
        std::puts("Usage: llvos-as [FILE] [-o OUTPUT]\n"
                  "Assemble LLVM IR or a checked distributed program into LLVM bitcode.");
    else if (tool == "llvm-dis")
        std::puts("Usage: llvos-dis [FILE] [-o OUTPUT]\n"
                  "Disassemble bitcode to standard LLVM IR, preserving a stored LLVOS program.");
    else if (tool == "opt")
        std::puts("Usage: llvos-opt [-O0|-O1|-O2|-O3|-Os|-Oz] [-S] [FILE] [-o OUTPUT]\n"
                  "Read FILE, or stdin if FILE is omitted or '-'.\n"
                  "For distributed jobs, select a level (also -passes='default<O2>') or a rank-local JIT pipeline.\n"
                  "Supported -passes lists: instcombine, simplifycfg, instcombine,simplifycfg.\n"
                  "Use -passes=verify to check the program without changing its JIT policy.\n"
                  "The --print-passes list applies to ordinary LLVM IR.");
    else
        std::puts("Usage: llvos-lli [--llvos-broadcast|--llvos-per-rank] [--llvos-arg=NAME=VALUE]... FILE\n"
                  "Run LLVM IR or a distributed program. Use mpiexec for multiple ranks.\n"
                  "For distributed jobs choose the same input mode on every rank.\n"
                  "  --llvos-broadcast  Only rank zero reads FILE or stdin (-).\n"
                  "  --llvos-per-rank   Each rank opens its copy of FILE after MPI starts.\n"
                  "  --llvos-arg=N=512  Bind @boot(i64 %N). Repeat for each typed parameter on every rank.\n"
                  "  --llvos-backend=cpu  This build supports offline GPU code generation only.\n"
                  "Automatic mode requires the same readable input on every rank.\n"
                  "LLVOS_MPI_START_TIMEOUT_SECONDS limits automatic MPI startup (default 5).");
    if (tool != "llvos-link")
        std::printf("For all ordinary LLVM options see %s --help in the configured LLVM installation.\n",
                    tool.c_str());
    return true;
}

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
    const std::string command = fs::path(args.front()).filename().string();
    const auto tool = llvmTool(command);
    try {
        if (tool == "llvos") {
            configureReader();
            execute(driver().parent_path() / "llvos-cli", std::move(args));
        }
        if (information(args, command, tool)) return 0;
        if (tool == "llvos-link") execute(driver().parent_path() / "llvos-tool", std::move(args));
        if (tool == "llvm-dis") stock(std::move(args), tool);
        if (tool != "llvm-as" && tool != "opt" && tool != "lli")
            throw std::runtime_error("unknown tool");
        const auto opts = options(args, tool);
        if (opts.passthrough && !opts.broadcast && !opts.perRank) stock(std::move(args), tool);
        const auto file = opts.inputFile(args);
        // Explicit modes can enter MPI before any process touches the input.
        if (opts.broadcast || opts.perRank) launch(opts, file);
        if (!opts.ambiguous && (file == "-" ? isatty(STDIN_FILENO) : !candidate(file)))
            stock(std::move(args), tool);
        // Only an ambiguous file or a pipe needs the linked LLVM and
        // Lean readers. Preserve argv[0], program arguments and stdin.
        execute(driver().parent_path() / "llvos-tool", std::move(args));
    } catch (const std::exception &e) {
        std::fprintf(stderr, "%s: %s\n", command.c_str(), e.what());
        return 1;
    }
}
