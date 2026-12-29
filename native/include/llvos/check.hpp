#pragma once

#include "check.h"
#include <cerrno>
#include <memory>
#include <string_view>
#include <system_error>
#include <vector>

namespace llvos {

class CheckResult {
    std::unique_ptr<llvos_check_result, decltype(&llvos_check_dispose)> result;
public:
    explicit CheckResult(llvos_check_result *p) : result(p, llvos_check_dispose) {
        if (!p) throw std::system_error(errno, std::generic_category(), "llvos check");
    }
    int exitCode() const noexcept { return llvos_check_exit_code(result.get()); }
    bool accepted() const noexcept { return exitCode() == 0; }
    // Valid until this result is destroyed or assigned a new handle.
    std::string_view json() const & noexcept {
        return {llvos_check_json(result.get()), llvos_check_json_size(result.get())};
    }
    std::string_view json() const && = delete;
};

inline CheckResult checkFile(const char *executable, const char *path,
                             const std::vector<const char *> &args = {}) {
    return CheckResult(llvos_check_file(executable, path, args.size(), args.data()));
}

inline CheckResult checkBuffer(const char *executable, std::string_view bytes,
                               const std::vector<const char *> &args = {}) {
    return CheckResult(llvos_check_buffer(executable, bytes.data(), bytes.size(), args.size(), args.data()));
}

} // namespace llvos
