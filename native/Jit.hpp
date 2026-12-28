#pragma once

#include "Runtime.hpp"
#include <llvm-c/LLJIT.h>

namespace llvos {

class Jit {
    LLVMOrcLLJITRef engine = nullptr;
public:
    Jit() = default;
    Jit(const Jit &) = delete;
    Jit &operator=(const Jit &) = delete;
    ~Jit();
    bool live() const { return engine != nullptr; }
    bool dispose();
    Entry prepare(const std::string &ir, bool o2, int rank);
};

} // namespace llvos
