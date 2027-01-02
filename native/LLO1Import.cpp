#include "LLO1Library.hpp"
#include <cstdio>
#include <exception>

int main(int argc, char **argv) {
    try {
        const auto text = llvos::cpu::linkLibraries({argv + 1, argv + argc});
        return std::fwrite(text.data(), 1, text.size(), stdout) != text.size() || std::fflush(stdout) != 0;
    } catch (const std::exception &e) {
        std::fprintf(stderr, "%s\n", e.what());
        return 1;
    }
}
