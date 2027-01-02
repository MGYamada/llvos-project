#include "Command.hpp"
#include <cerrno>
#include <cstdlib>
#include <stdexcept>
#include <system_error>
#include <unistd.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif

namespace llvos::cli {

// The driver and the linked reader receive the same argv[0]. Use the
// original spelling for LLVOS diagnostics and the LLVM spelling for dispatch.
std::string llvmTool(const std::string &command) {
    if (command == "llvos-as") return "llvm-as";
    if (command == "llvos-dis") return "llvm-dis";
    if (command == "llvos-opt") return "opt";
    if (command == "llvos-lli") return "lli";
    return command;
}

// The pair can be copied together to a compute node with a different
// filesystem layout. Never look up the runner on the user's PATH.
fs::path driver() {
#ifdef __APPLE__
    uint32_t size = 0;
    _NSGetExecutablePath(nullptr, &size);
    std::vector<char> path(size);
    if (_NSGetExecutablePath(path.data(), &size)) throw std::runtime_error("cannot locate LLVOS tools");
    return fs::canonical(path.data());
#else
    return fs::canonical("/proc/self/exe");
#endif
}

void configureReader() {
    const auto config = driver().parent_path().parent_path() / "llvos.link";
    if (setenv("LLVOS_LINK_CONFIG", config.c_str(), 0))
        throw std::system_error(errno, std::generic_category(), "cannot configure LLVOS reader");
}

[[noreturn]] void execute(const fs::path &path, Args args) {
    std::error_code ec;
    if (fs::equivalent(path, driver(), ec))
        throw std::runtime_error("recursive LLVM tool selection: " + path.string());
    std::vector<char *> argv;
    for (auto &s : args) argv.push_back(s.data());
    argv.push_back(nullptr);
    execv(path.c_str(), argv.data());
    throw std::system_error(errno, std::generic_category(), "cannot execute " + path.string());
}

fs::path stockPath(const std::string &tool) {
    const auto path = fs::path(LLVOS_LLVM_BIN) / tool;
    std::error_code ec;
    if (fs::equivalent(path, driver().parent_path() / "llvos-driver", ec))
        throw std::runtime_error("recursive LLVM tool selection: " + path.string());
    return path;
}

[[noreturn]] void stock(Args args, const std::string &tool) {
    const auto path = stockPath(tool);
    args.front() = args.front().find('/') == std::string::npos ? tool : path.string();
    execute(path, std::move(args));
}

} // namespace llvos::cli
