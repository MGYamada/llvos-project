#include "Bitcode.hpp"
#include "Command.hpp"
#include "Detection.hpp"
#include "ToolInput.hpp"
#include <algorithm>
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <iterator>
#include <stdexcept>
#include <string_view>
#include <system_error>
#include <unistd.h>

using namespace llvos::cli;

namespace {
// Only consult this table for implicit stdin. LLVM still parses the original
// arguments and produces its own diagnostics for an unknown option.
bool unknownOptFlag(std::string_view arg) {
    static constexpr std::string_view flags[] = {
#include "llvos_opt_flags.inc"
    };
    return !std::binary_search(std::begin(flags), std::end(flags), arg.substr(0, arg.find('=')));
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
// text stream. Only an ASCII dispatch tag and checked JSON cross this edge.
void unpack() {
    llvos::Bitcode module;
    const auto data = llvos::readInput("-");
    auto program = module.read(data);
    if (!program) return;
    const auto &image = program->image;
    if (std::putchar(program->o2 ? '2' : '0') == EOF ||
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
        if (tool == "llvos-tool" && args.size() == 2 && args[1] == "--unpack") {
            unpack();
            return 0;
        }
        if (tool != "llvm-as" && tool != "opt" && tool != "lli")
            throw std::runtime_error("unknown tool");
        const auto opts = options(args, tool);
        if (tool == "opt" && !opts.input &&
            std::any_of(opts.unsupported.begin(), opts.unsupported.end(), unknownOptFlag))
            stock(std::move(args), tool);
        file = opts.input ? args[opts.input] : "-";
        std::string bytes;
        try {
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
            setenv("LLVOS_LINK_CONFIG", LLVOS_LINK_CONFIG, 0);
            program = llvos::compileSource(bytes);
            program->o2 = opts.o2;
            module.create(*program, file);
        } else if (opts.o2 && !program->o2) {
            program->o2 = true;
            module.setO2(*program);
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
        supply(module.ir());
        stock(std::move(args), tool);
    } catch (const std::exception &e) {
        std::fprintf(stderr, "%s: %s%s%s\n", command.c_str(), file.c_str(),
                     file.empty() ? "" : ": ", e.what());
        return 1;
    }
}
