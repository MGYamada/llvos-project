#include "Command.hpp"
#include <cstdio>
#include <fstream>
#include <stdexcept>

using namespace llvos::cli;

namespace {

bool information(const Args &args, const std::string &command, const std::string &tool) {
    if (args.size() != 2 || (command == tool && command != "llvos-link")) return false;
    const auto &arg = args[1];
    if (tool == "opt" && (arg == "--print-passes" || arg == "-print-passes")) {
        std::fputs("llvos-opt: Use -passes=verify for generated LLVM IR. "
                   "For distributed programs, select -O0 or -O2 at launch.\n", stderr);
        return false;
    }
    const bool version = arg == "--version" || arg == "-version";
    if (!version && arg != "--help" && arg != "-help" && arg != "-h") return false;
    std::printf("LLVOS %s (%s, LLVM %s)\n", LLVOS_VERSION, command.c_str(), LLVOS_LLVM_VERSION);
    if (version) return true;
    if (tool == "llvos-link") {
        std::puts("Usage: llvos-link ENTRY.llo LIBRARY.{ll,bc}... [--entry=NAME] -o IMAGE\n"
                  "Verify the LLVM libraries and save the selected LLO 1 entry as an Image.");
        return true;
    }
    if (tool == "lli")
        std::puts("Usage: llvos-lli [--llvos-broadcast|--llvos-per-rank] FILE.llo [OPTIONS]\n"
                  "Choose the same input mode on every rank. Launch with mpiexec.\n"
                  "  --llvos-broadcast  Only rank zero reads the source and libraries. Use - for stdin.\n"
                  "  --llvos-per-rank   Every rank reads its local files after MPI starts.\n"
                  "  --entry=NAME       Select a distributed entry.\n"
                  "  --link-llvm=FILE   Link an ordinary .ll or .bc calculation library.\n"
                  "  --llvos-arg=N=512  Bind a scalar, array or array length.\n"
                  "  --llvos-part=a=0:[1,2]  Supply a local part of a distributed array.\n"
                  "  --dump-arrays  --kernel-limit=N  --trace=FILE  --replay=FILE  -O0  -O2\n"
                  "LLVOS_MPI_START_TIMEOUT_SECONDS limits automatic MPI startup (default 5).\n"
                  "For a saved Image use llvos-image IMAGE [OPTIONS].");
    else std::printf("Usage: %s [LLVM options] [FILE] [-o OUTPUT]\n", command.c_str());
    std::printf("For ordinary LLVM options see %s --help in the configured LLVM installation.\n", tool.c_str());
    return true;
}

[[noreturn]] void link(const Args &args) {
    Args cli{"llvos", "--emit-image"};
    std::string entry, output;
    for (size_t i = 1; i < args.size(); ++i) {
        const auto &a = args[i];
        if (a == "-o") {
            if (++i == args.size() || !output.empty()) throw std::runtime_error("expected one -o IMAGE");
            output = args[i];
        } else if (a.rfind("--entry=", 0) == 0) cli.push_back(a);
        else if (fs::path(a).extension() == ".llo") {
            if (!entry.empty()) throw std::runtime_error("expected one .llo source");
            entry = a;
        } else if (fs::path(a).extension() == ".ll" || fs::path(a).extension() == ".bc")
            cli.push_back("--link-llvm=" + a);
        else throw std::runtime_error("expected a .llo source and .ll or .bc libraries");
    }
    if (entry.empty() || output.empty() || output == "-")
        throw std::runtime_error("usage: llvos-link ENTRY.llo LIBRARY.{ll,bc}... -o IMAGE");
    cli.insert(cli.end(), {entry, "-o", output});
    configureReader();
    execute(driver().parent_path() / "llvos-cli", std::move(cli));
}

// Never look past an ordinary LLVM input into the arguments of @main.
// Explicit MPI modes enter the runner before any rank tries to open a file.
bool distributed(const Args &args) {
    for (size_t i = 1; i < args.size(); ++i) {
        const auto &arg = args[i];
        if (arg == "--llvos-broadcast" || arg == "--llvos-per-rank" || arg == "--llvos-arg") return true;
        if (arg == "--help" || arg == "--version" || arg == "-help" || arg == "-version" ||
            arg == "-" || arg.rfind("@", 0) == 0) return false;
        if (arg == "-load" || arg == "--load" || arg == "-entry-function" ||
            arg == "--entry-function" || arg == "-jit-kind" || arg == "--jit-kind") { ++i; continue; }
        if (!arg.empty() && arg[0] == '-') continue;
        if (fs::path(arg).extension() != ".llo") return false;
        // Preserve ordinary LLVM in a .llo file when no LLVOS mode was requested.
        std::error_code ec;
        if (!fs::is_regular_file(arg, ec)) return true;
        std::ifstream in(arg, std::ios::binary);
        for (std::string line; std::getline(in, line);) {
            const auto start = line.find_first_not_of(" \t\r");
            if (start == line.npos || line[start] == ';') continue;
            return line.compare(start, 3, "llo") == 0;
        }
        return true;
    }
    return false;
}

} // namespace

int main(int argc, char **argv) {
    Args args(argv, argv + argc);
    const auto command = fs::path(args.front()).filename().string();
    const auto tool = llvmTool(command);
    try {
        if (tool == "llvos") {
            configureReader();
            execute(driver().parent_path() / "llvos-cli", std::move(args));
        }
        if (information(args, command, tool)) return 0;
        if (tool == "llvos-link") link(args);
        if (tool == "lli" && distributed(args)) execute(driver().parent_path() / "llvos-run", std::move(args));
        if (tool == "lli" || tool == "llvm-as" || tool == "llvm-dis" || tool == "opt")
            stock(std::move(args), tool);
        throw std::runtime_error("unknown tool");
    } catch (const std::exception &e) {
        std::fprintf(stderr, "%s: %s\n", command.c_str(), e.what());
        return 1;
    }
}
