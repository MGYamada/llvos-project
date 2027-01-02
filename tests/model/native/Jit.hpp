#pragma once

#include "Runtime.hpp"
#include "Program.hpp"
#include "ObjectCache.hpp"
#include <llvm-c/LLJIT.h>

namespace llvos {

class Jit {
    LLVMOrcLLJITRef engine = nullptr;
    ObjectCache cache;
public:
    Jit() = default;
    Jit(const Jit &) = delete;
    Jit &operator=(const Jit &) = delete;
    ~Jit();
    bool live() const { return engine != nullptr; }
    bool dispose();
    Entry prepare(const std::string &ir, const Program &program, const World &world,
                  const std::string &domains);
};

} // namespace llvos
