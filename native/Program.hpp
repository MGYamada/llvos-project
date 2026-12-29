#pragma once

#include "Policy.hpp"
#include <string>
#include <string_view>

namespace llvos {

inline constexpr unsigned adapterVersion = 12;

// At launch the canonical template becomes a binding, which is also
// the identity used by trace replay. Bindings are never written to bitcode.
// Optimizer policy belongs to the containing file, never to this string.
struct Program {
    std::string image;
    Policy policy = Policy::Default;
    bool shared = false;

    bool startsWith(std::string_view tag) const { return image.compare(0, tag.size(), tag) == 0; }
    bool isTemplate() const { return startsWith("{\"template\":"); }
    bool isBinding() const { return startsWith("{\"binding\":"); }
    std::string_view kind() const {
        if (isTemplate()) return "T";
        if (startsWith("{\"control\":")) return "C";
        return "P";
    }
};

} // namespace llvos
