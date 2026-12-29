#include "Bitcode.hpp"
#include "Command.hpp"
#include "Detection.hpp"
#include "ToolInput.hpp"
#include <llvm-c/Core.h>
#include <llvm/Support/Program.h>
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <optional>
#include <stdexcept>
#include <system_error>
#include <unistd.h>

using namespace llvos::cli;

namespace {
// LLVM parses option names and values before --print-passes exits. Check
// only the unrecognized flags, with no input, output path or diagnostics.
// On rejection the real invocation reports the error with the original argv.
bool optRejects(const Args &flags) {
    const auto opt = stockPath("opt").string();
    std::vector<llvm::StringRef> probe{opt, "--print-passes"};
    for (llvm::StringRef flag : flags) {
        // Plugins may register their own options. Never load them twice.
        const auto name = flag.split('=').first;
        if (name == "-load" || name == "-load-pass-plugin" || name == "-x86-lvi-load-opt-plugin")
            return false;
        probe.push_back(flag);
    }
    const std::optional<llvm::StringRef> discard = llvm::StringRef();
    const int status = llvm::sys::ExecuteAndWait(opt, probe, std::nullopt, {discard, discard, discard});
    if (status < 0) throw std::runtime_error("cannot check arguments with " + opt);
    return status != 0;
}

// A required operand makes the first parse fail and the second succeed.
// Do not teach the driver a second, incomplete table of LLVM options.
bool takesValue(const std::string &flag, const std::string &word) {
    // Bind the value explicitly so the probe cannot mistake a leading
    // dash for another option, including an early exit or plugin request.
    return optRejects({flag}) && !optRejects({flag + "=" + word});
}

// Rewind a consumed pipe (including arbitrary binary input) or supply LLVM
// with the generated IR. No filename is exposed to LLVM or left on disk.
void supply(const std::string &bytes) {
    FILE *file = std::tmpfile();
    if (!file || std::fwrite(bytes.data(), 1, bytes.size(), file) != bytes.size() ||
        std::fseek(file, 0, SEEK_SET) || dup2(fileno(file), STDIN_FILENO) < 0)
        throw std::system_error(errno, std::generic_category(), "cannot buffer input");
    if (fileno(file) != STDIN_FILENO) std::fclose(file);
}

// Private bridge to the Lake-built llvos. Never send bitcode through a
// text stream. Inspection additionally requests a single line of display
// metadata before the dispatch tag and the complete original image.
void unpack(bool notes) {
    llvos::Bitcode module;
    const auto data = llvos::readInput("-");
    auto program = module.read(data);
    if (!program) return;
    if (notes) {
        auto calls = module.callNotes();
        if ((!calls.empty() && std::fwrite(calls.data(), 1, calls.size(), stdout) != calls.size()) ||
            std::putchar('\n') == EOF)
            throw std::runtime_error("cannot write call table");
    }
    const auto &image = program->image;
    if (std::putchar(llvos::spec(program->policy).tag) == EOF ||
        std::fwrite(image.data(), 1, image.size(), stdout) != image.size() || std::fflush(stdout))
        throw std::runtime_error("cannot write program image");
}
} // namespace

int main(int argc, char **argv) {
    Args args(argv, argv + argc);
    const std::string command = fs::path(args.front()).filename().string();
    const auto tool = llvmTool(command);
    std::string file;
    try {
        if (tool == "llvos-tool" && args.size() == 2 && args[1] == "--llvos-probe") {
            unsigned major, minor, patch;
            LLVMGetVersion(&major, &minor, &patch);
            std::printf("%u.%u.%u\n%s\n", major, minor, patch, stockPath("llvm-as").parent_path().c_str());
            return std::fflush(stdout) == 0 ? 0 : 1;
        }
        if (tool == "llvos-tool" && args.size() == 2 &&
            (args[1] == "--unpack" || args[1] == "--unpack-with-calls")) {
            unpack(args[1] == "--unpack-with-calls");
            return 0;
        }
        if (tool == "llvos-link") {
            std::string output;
            supply(linkWorkers(args, output));
            stock({"llvm-as", "-", "-o", output}, "llvm-as");
        }
        if (tool != "llvm-as" && tool != "opt" && tool != "lli")
            throw std::runtime_error("unknown tool");
        const auto opts = options(args, tool, takesValue);
        file = opts.inputFile(args);
        if (opts.passthrough || (file == "-" && isatty(STDIN_FILENO)))
            stock(std::move(args), tool);
        if (tool == "opt" && file == "-" && !opts.unsupported.empty() && optRejects(opts.unsupported))
            stock(std::move(args), tool);
        std::string bytes;
        try {
            // Ambiguous options may have bypassed the driver's regular-file filter.
            std::error_code ec;
            if (file != "-" && !fs::is_regular_file(file, ec)) stock(std::move(args), tool);
            bytes = llvos::readInput(file);
        } catch (const std::system_error &) {
            if (file != "-") stock(std::move(args), tool);
            throw;
        }
        const bool source = llvos::isSource(bytes);
        llvos::Bitcode module;
        std::optional<llvos::Program> program;
        if (!source && (tool != "llvm-as" || !llvos::bitcodeMagic(bytes))) {
            try {
                program = module.read(bytes);
            } catch (const std::runtime_error &) {
                if (tool != "lli") throw;
                // Defer the diagnostic to the coordinated MPI startup path.
                supply(bytes);
                launch(opts, file);
            }
        }
        if (!source && !program) {
            if (file == "-") supply(bytes);
            stock(std::move(args), tool);
        }
        requireSupported(opts, tool);
        if (tool == "lli") {
            supply(bytes);
            launch(opts, file);
        }
        if (source) {
            std::string calls;
            program = llvos::compileSource(bytes, &calls);
            program->policy = opts.policy;
            module.create(*program, file, calls);
        } else if (opts.policyStart && opts.policy != program->policy) {
            program->policy = opts.policy;
            module.setPolicy(*program);
        }
        llvos::checkProgram(*program);
        auto output = opts.output;
        if (tool == "llvm-as" && output.empty() && file != "-") {
            auto path = fs::path(file);
            if (path.extension() == ".llo" || path.extension() == ".ll")
                path.replace_extension(".bc");
            else path += ".bc";
            output = path.string();
        }
        if (file != "-" && !output.empty() && output != "-") {
            std::error_code ec;
            if (fs::equivalent(file, output, ec))
                throw std::runtime_error("refusing to overwrite the input program");
        }
        if (opts.input) args[opts.input] = "-";
        if (opts.output.empty() && !output.empty())
            args.insert(args.begin() + 1, {"-o", output});
        // The requested optimization runs on specialized kernels at launch.
        // Only verify the carrier here. LLVM 23 no longer accepts -Os/-Oz.
        if (opts.policyStart) {
            args[opts.policyStart] = "-passes=verify";
            args.erase(args.begin() + opts.policyStart + 1, args.begin() + opts.policyEnd);
        }
        supply(module.ir());
        stock(std::move(args), tool);
    } catch (const std::exception &e) {
        std::fprintf(stderr, "%s: %s%s%s\n", command.c_str(), file.c_str(),
                     file.empty() ? "" : ": ", e.what());
        return 1;
    }
}
