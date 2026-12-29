#pragma once

#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>

namespace llvos {

// Keep each on-disk code exactly one byte so changing the policy never
// requires replacing the carrier global. Old readers reject unfamiliar tags.
// The two original codes also retain their embedded and MPI representations.
enum class Policy : unsigned char {
    Default = 0, O2 = 1, O0 = 'n', O1 = '1', O3 = '3', Os = 's', Oz = 'z',
    Combine = 'i', Simplify = 'c', CombineSimplify = 'p'
};

struct PolicySpec {
    Policy value;
    char tag;
    const char *name;
};

inline constexpr PolicySpec policies[] = {
    {Policy::Default, '0', "default"}, {Policy::O0, 'n', "O0"},
    {Policy::O1, '1', "O1"}, {Policy::O2, '2', "O2"}, {Policy::O3, '3', "O3"},
    {Policy::Os, 's', "Os"}, {Policy::Oz, 'z', "Oz"},
    {Policy::Combine, 'i', "instcombine"}, {Policy::Simplify, 'c', "simplifycfg"},
    {Policy::CombineSimplify, 'p', "instcombine,simplifycfg"}
};

inline const PolicySpec &spec(Policy value) {
    for (const auto &p : policies)
        if (p.value == value) return p;
    throw std::runtime_error("unknown JIT policy");
}

inline std::optional<Policy> policyOption(std::string_view arg) {
    for (const auto &p : policies) {
        if (p.value == Policy::Default) continue;
        if (*p.name == 'O') {
            if (arg == std::string("-") + p.name || arg == std::string("-passes=default<") + p.name + ">")
                return p.value;
        } else if (arg == std::string("-passes=") + p.name) return p.value;
    }
    return {};
}

} // namespace llvos
