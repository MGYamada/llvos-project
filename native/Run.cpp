#include "Bitcode.hpp"
#include "Launch.hpp"
#include "ToolInput.hpp"
#include <cstdio>
#include <stdexcept>

int main(int argc, char **argv) {
    if (argc != 3 || (std::string_view(argv[1]) != "--llvos-broadcast" &&
                      std::string_view(argv[1]) != "--llvos-per-rank" &&
                      std::string_view(argv[1]) != "--stdin")) {
        std::fprintf(stderr, "Use llvos-lli [--llvos-broadcast|--llvos-per-rank] FILE\n");
        return 1;
    }
    const bool broadcast = std::string_view(argv[1]) == "--llvos-broadcast";
    const bool buffered = std::string_view(argv[1]) == "--stdin";
    const std::string file = argv[2];
    auto load = [&]() -> llvos::Program {
        try {
            const auto bytes = llvos::readInput(buffered ? "-" : file);
            if (llvos::isSource(bytes)) return llvos::compileSource(bytes);
            llvos::Bitcode module;
            auto program = module.read(bytes);
            if (!program)
                throw std::runtime_error("expected distributed bitcode or 'define llo @boot()'. "
                                         "For ordinary LLVM input use llvos-lli without LLVOS flags");
            return std::move(*program);
        } catch (const std::exception &e) {
            throw std::runtime_error(file + ": " + e.what());
        }
    };
    return llvos::launch(argc, argv, {load, llvos::checkProgram, broadcast});
}
