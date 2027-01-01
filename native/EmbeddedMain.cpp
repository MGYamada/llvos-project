#include "Launch.hpp"

extern "C" {
extern const char LLVOS_EMBED_IMAGE[];
extern const int LLVOS_EMBED_SHARED;
extern const int LLVOS_EMBED_POLICY;
}

int main(int argc, char **argv) {
    return llvos::launch(argc, argv, {[] {
        return llvos::Program{LLVOS_EMBED_IMAGE, static_cast<llvos::Policy>(LLVOS_EMBED_POLICY), LLVOS_EMBED_SHARED != 0};
    }, nullptr, false, nullptr, {argv + 1, argv + argc}});
}
