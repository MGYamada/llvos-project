#include "Bitcode.hpp"
#include "Launch.hpp"
#include "ToolInput.hpp"
#include <charconv>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <future>
#include <optional>
#include <stdexcept>
#include <system_error>
#include <thread>
#include <unistd.h>

namespace {

constexpr int defaultTimeout = 5;

// In automatic mode one process may have exec'd ordinary lli while another
// found a distributed program. MPI_Init_thread itself can then block. The
// monitor must not call MPI, or rely on the initializing thread for cleanup.
class StartupDeadline {
    std::promise<void> ready;
    std::thread monitor;

public:
    StartupDeadline(const std::string &file, int seconds) {
        const auto message = "llvos-lli: MPI startup timed out after " + std::to_string(seconds) +
            "s in automatic mode for " + file + ". Check that all ranks have the same input. "
            "Use --llvos-per-rank or --llvos-broadcast, or increase LLVOS_MPI_START_TIMEOUT_SECONDS.\n";
        monitor = std::thread([done = ready.get_future(), seconds, message] {
            if (done.wait_for(std::chrono::seconds(seconds)) == std::future_status::timeout) {
                // Avoid stdio locks and exit handlers while MPI may be blocked.
                const auto written = write(STDERR_FILENO, message.data(), message.size());
                (void)written;
                std::_Exit(EXIT_FAILURE);
            }
        });
    }

    ~StartupDeadline() {
        ready.set_value();
        monitor.join();
    }
};

} // namespace

int main(int argc, char **argv) {
    if (argc == 2 && std::string_view(argv[1]) == "--llvos-probe")
        return llvos::probeRuntime();
    if (argc < 3 || (std::string_view(argv[1]) != "--llvos-broadcast" &&
                      std::string_view(argv[1]) != "--llvos-per-rank" &&
                      std::string_view(argv[1]) != "--stdin")) {
        std::fprintf(stderr, "Use llvos-lli [--llvos-broadcast|--llvos-per-rank] [--llvos-arg=NAME=VALUE] FILE\n");
        return 1;
    }
    const bool broadcast = std::string_view(argv[1]) == "--llvos-broadcast";
    const bool buffered = std::string_view(argv[1]) == "--stdin";
    const std::string file = argv[2];
    std::optional<StartupDeadline> deadline;
    bool invalidTimeout = false;
    if (buffered) {
        int seconds = defaultTimeout;
        if (const char *value = std::getenv("LLVOS_MPI_START_TIMEOUT_SECONDS")) {
            const auto end = value + std::char_traits<char>::length(value);
            const auto parsed = std::from_chars(value, end, seconds);
            invalidTimeout = parsed.ec != std::errc{} || parsed.ptr != end || seconds <= 0;
        }
        // Even a bad setting on just one rank must reach the input vote.
        try {
            deadline.emplace(file, invalidTimeout ? defaultTimeout : seconds);
        } catch (const std::system_error &e) {
            std::fprintf(stderr, "llvos-lli: cannot monitor MPI startup: %s\n", e.what());
            return 1;
        }
    }
    auto load = [&]() -> llvos::Program {
        // This callback follows the first all-rank vote. Input checking,
        // specialization, JIT and program execution have no time limit.
        deadline.reset();
        if (invalidTimeout)
            throw std::runtime_error("LLVOS_MPI_START_TIMEOUT_SECONDS must be a positive integer");
        const auto bytes = llvos::readInput(buffered ? "-" : file);
        if (llvos::isSource(bytes)) return llvos::compileSource(bytes);
        llvos::Bitcode module;
        auto program = module.read(bytes);
        if (!program)
            throw std::runtime_error("expected distributed bitcode or a 'define llo @boot' entry. "
                                     "For ordinary LLVM input use llvos-lli without LLVOS flags");
        return std::move(*program);
    };
    return llvos::launch(argc, argv, {load, llvos::checkProgram, broadcast, file.c_str(),
                                     {argv + 3, argv + argc}});
}
