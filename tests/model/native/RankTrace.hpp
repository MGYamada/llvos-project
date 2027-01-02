#pragma once

#include <cstdint>
#include <cstdio>
#include <string>

namespace llvos {

// Opt-in observation on the MPI thread. Capture completed operations and
// actual buffer contents. The expected trace is computed offline by Lean.
class RankTrace {
    std::FILE *stream = nullptr;
    void write(const char *kind, const uint64_t *values, size_t count) const;
public:
    enum class Kind { window, protocol, lifetime, host };
    RankTrace() = default;
    RankTrace(const RankTrace &) = delete;
    RankTrace &operator=(const RankTrace &) = delete;
    ~RankTrace();

    void open(Kind kind, const char *directory, int size, int rank, uint64_t run,
              const std::string &domains, const char *image);
    explicit operator bool() const { return stream != nullptr; }

    template<class... Args>
    void event(const char *kind, Args... args) const {
        if (!stream) return;
        const uint64_t values[] = {static_cast<uint64_t>(args)...};
        write(kind, values, sizeof...(args));
    }
    void task(uint64_t step, uint64_t id, uint64_t region, uint64_t reads) const;
    void data(uint64_t step, uint64_t handle, const uint64_t *words, uint64_t count) const;
    void text(const char *kind, const std::string &value) const;
    bool finish();
};

} // namespace llvos
