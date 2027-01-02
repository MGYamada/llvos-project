#include "Command.hpp"
#include <stdexcept>

namespace llvos::cli {

std::string Options::inputFile(const Args &args) const {
    if (!input || args[input] == "/dev/stdin" || args[input] == "/dev/fd/0") return "-";
    return args[input];
}

// This is not a second LLVM option parser. Only intercept unambiguous
// single-input invocations. Let LLVM handle informational flags, response
// files, other tool modes, diagnostics and the complete ordinary CLI.
Options options(const Args &args, const std::string &tool, TakesValue takesValue) {
    Options result;
    bool positional = false;
    for (size_t i = 1; i < args.size(); ++i) {
        const size_t start = i;
        auto arg = args[i];
        if (!positional && arg == "--") { positional = true; continue; }
        if (!positional && !arg.empty() && arg.front() == '@') {
            result.passthrough = true;
            break;
        }
        if (positional || arg.size() < 2 || arg.front() != '-') {
            if (result.input) result.passthrough = true;
            result.input = i;
            if (tool == "lli") {
                // Ordinary main receives argv verbatim. For a distributed
                // invocation validate *all* trailing arguments after MPI
                // starts, so an extra argument on one rank enters the vote.
                result.parameters.insert(result.parameters.end(), args.begin() + i + 1, args.end());
                break;
            }
            continue;
        }
        if (tool == "lli" && (arg == "--llvos-arg" || arg.find("--llvos-arg=") == 0 ||
                              arg.find("--llvos-backend=") == 0)) {
            result.parameters.push_back(arg);
            continue;
        }
        if (arg[1] == '-') arg.erase(0, 1);
        // Keep the original argv intact for LLVM. Both spellings of a pass
        // pipeline consume its value, even when the input name is omitted.
        if (tool == "opt") {
            if (arg == "-p" || arg.compare(0, 3, "-p=") == 0) arg.replace(0, 2, "-passes");
            if (arg == "-passes" && i + 1 < args.size()) arg += "=" + args[++i];
            if (arg == "-print-passes=0" || arg == "-print-passes=false" ||
                arg == "-print-passes=False" || arg == "-print-passes=FALSE") continue;
        }
        if (arg == "-llvos-broadcast" && tool == "lli") {
            result.broadcast = true;
        } else if (arg == "-llvos-per-rank" && tool == "lli") {
            result.perRank = true;
        } else if (arg == "-o" && tool != "lli" && i + 1 < args.size()) {
            result.output = args[++i];
        } else if (arg.compare(0, 3, "-o=") == 0 && tool != "lli") {
            result.output = arg.substr(3);
        } else if (auto p = tool == "opt" ? policyOption(arg) : std::nullopt) {
            if (result.policyStart) result.unsupported.push_back(arg);
            result.policyStart = start;
            result.policyEnd = i + 1;
            result.policy = *p;
        } else if ((tool == "opt" && (arg == "-S" || arg == "-passes=verify")) ||
                   (tool == "lli" && arg == "-jit-kind=orc") ||
                   (tool != "lli" && (arg == "-disable-output" || arg == "-f")) ||
                   (tool == "llvm-as" && arg == "-module-hash")) {
            continue;
        } else if (arg == "-help" || arg == "-h" || arg == "-version" ||
                   arg.compare(0, 5, "-help") == 0 || arg == "-print-passes" ||
                   arg.compare(0, 14, "-print-passes=") == 0) {
            result.passthrough = true;
            break;
        } else {
            result.unsupported.push_back(arg);
            // Do not consume an option value as an input file.
            if ((arg == "-o" && tool != "lli") || arg == "-passes" ||
                arg == "-load" || arg == "-load-pass-plugin" ||
                arg == "-entry-function" || arg == "-jit-kind" || arg == "-mtriple" ||
                arg == "-mcpu" || arg == "-march" || arg == "-data-layout") {
                if (++i == args.size()) result.passthrough = true;
                else if (tool == "opt") result.unsupported.back() += "=" + args[i];
            } else if (tool == "opt" && arg.find('=') == arg.npos && i + 1 < args.size() &&
                       args[i + 1].find('@') != 0) {
                // Even "-o" or "--version" can be a value. Stop here so
                // the linked reader resolves this before parsing any more
                // options, counting inputs or deciding to pass through.
                if (!takesValue) {
                    result.ambiguous = true;
                    break;
                }
                if (takesValue(arg, args[i + 1])) result.unsupported.back() += "=" + args[++i];
            }
        }
    }
    // opt reads stdin when the input is omitted. Classify the stream before
    // deciding whether an option can be passed to the ordinary optimizer.
    if (tool != "opt" && !result.unsupported.empty() && !result.input) result.passthrough = true;
    return result;
}

void requireSupported(const Options &opts, const std::string &tool) {
    if (opts.broadcast && opts.perRank)
        throw std::runtime_error("choose either --llvos-broadcast or --llvos-per-rank");
    if (tool == "opt" && !opts.unsupported.empty())
        throw std::runtime_error("unsupported option '" + opts.unsupported.front() +
                                 "' for a distributed program. Use -O0, -O1, -O2, -O3, -Os or -Oz for rank-local JIT optimization "
                                 "or -passes=verify to check the program");
    if (!opts.unsupported.empty() || opts.passthrough)
        throw std::runtime_error("unsupported arguments for a distributed program; "
                                 "use llvos-as, llvos-opt -O2 or llvos-lli [--llvos-broadcast|--llvos-per-rank] FILE");
}

[[noreturn]] void launch(const Options &opts, const std::string &file) {
    requireSupported(opts, "lli");
    if (opts.perRank && file == "-")
        throw std::runtime_error("--llvos-per-rank requires a file. Use --llvos-broadcast - for stdin");
    const auto mode = opts.broadcast ? "--llvos-broadcast" : opts.perRank ? "--llvos-per-rank" : "--stdin";
    Args args = {"llvos-lli", mode, file};
    args.insert(args.end(), opts.parameters.begin(), opts.parameters.end());
    execute(driver().parent_path() / "llvos-run", std::move(args));
}

} // namespace llvos::cli
