#pragma once

#include "Program.hpp"
#include <llvm-c/Core.h>
#include <optional>
#include <string_view>

namespace llvos {

// The LLVM module owns the carrier and any other IR. Changing policy only
// replaces the initializer, preserving all unrelated definitions and uses.
class Bitcode {
    LLVMContextRef context = nullptr;
    LLVMModuleRef module = nullptr;
    LLVMValueRef carrier = nullptr;
    void verify() const;
public:
    Bitcode() = default;
    Bitcode(const Bitcode &) = delete;
    Bitcode &operator=(const Bitcode &) = delete;
    ~Bitcode();

    std::optional<Program> read(const std::string &bytes);
    void create(const Program &program, const std::string &name, const std::string &calls);
    std::string_view callNotes() const;
    void setPolicy(const Program &program);
    std::string ir() const;
};

} // namespace llvos
