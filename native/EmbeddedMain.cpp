#include "Launch.hpp"

extern "C" {
extern const char llvos_image[];
extern const int llvos_shared;
extern const int llvos_jit_o2;
}

int main(int argc, char **argv) {
    return llvos::launch(argc, argv, {[] {
        return llvos::Program{llvos_image, llvos_jit_o2 != 0, llvos_shared != 0};
    }, nullptr, false, nullptr, {argv + 1, argv + argc}});
}
