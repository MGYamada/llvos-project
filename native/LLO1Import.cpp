#include "LLO1Library.hpp"
#include <llvm-c/Core.h>
#include <cstdio>
#include <exception>

int main(int argc, char **argv) {
    if (argc == 2 && std::string(argv[1]) == "--llvos-probe") {
        unsigned major, minor, patch;
        LLVMGetVersion(&major, &minor, &patch);
        std::printf("%u.%u.%u\n%s\n", major, minor, patch, LLVOS_LLVM_BIN);
        return std::fflush(stdout) != 0;
    }
    try {
        const auto text = llvos::cpu::linkLibraries({argv + 1, argv + argc});
        return std::fwrite(text.data(), 1, text.size(), stdout) != text.size() || std::fflush(stdout) != 0;
    } catch (const std::exception &e) {
        std::fprintf(stderr, "%s\n", e.what());
        return 1;
    }
}
