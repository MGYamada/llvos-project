#pragma once

#include <string>

namespace llvos {

// The canonical ABI image is also the identity used by trace replay.
// Optimizer policy belongs to the containing file, never to this string.
struct Program {
    std::string image;
    bool o2 = false;
    bool shared = false;
};

} // namespace llvos
