#pragma once

#include <string>
#include <string_view>
#include <llvm-c/LLJIT.h>

namespace llvos {

struct CacheKey {
    std::string_view abi, policy, program;
    int size, rank;
    std::string_view domains;
};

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
    bool lookup(LLVMOrcLLJITRef jit, const std::string &ir, const CacheKey &key);
    void load(LLVMOrcLLJITRef jit);
    void commit(int rank);
    const char *status() const { return state; }
    bool enabled() const { return directory >= 0; }
};

} // namespace llvos
