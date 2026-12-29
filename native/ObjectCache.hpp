#pragma once

#include "Program.hpp"
#include <llvm-c/LLJIT.h>

namespace llvos {

// One LLJIT instance handles exactly one specialized module. Keep the
// transform callback's state alive until ORC has shut down.
class ObjectCache {
    int directory = -1;
    std::string name, object;
    bool captured = false;
    const char *state = "off";

    static LLVMErrorRef capture(void *, LLVMMemoryBufferRef *) noexcept;
    bool readEntry(int file);
    bool publish();
public:
    ObjectCache() = default;
    ObjectCache(const ObjectCache &) = delete;
    ObjectCache &operator=(const ObjectCache &) = delete;
    ~ObjectCache();
    bool lookup(LLVMOrcLLJITRef jit, const std::string &ir, const Program &program,
                int size, int rank, const std::string &domains);
    void load(LLVMOrcLLJITRef jit);
    void commit(int rank);
    const char *status() const { return state; }
    bool enabled() const { return directory >= 0; }
};

} // namespace llvos
