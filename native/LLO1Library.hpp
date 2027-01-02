#pragma once

#include <string>
#include <vector>

namespace llvos::cpu {

// Validate auxiliary modules before LLVM can discard declarations. Return
// the linked definitions for the same Lean checker used by Image loading.
std::string linkLibraries(const std::vector<std::string> &paths);

} // namespace llvos::cpu
