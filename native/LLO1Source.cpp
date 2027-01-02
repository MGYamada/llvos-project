#include "LLO1Library.hpp"
#include "LLO1Runtime.hpp"
#include <llvm-c/Core.h>
#include <dlfcn.h>
#include <fstream>
#include <iostream>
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

// Ask the actual loader and libraries used by this runner. These two MPI
// inquiries are legal before MPI_Init. No rank or communicator is created.
static const char *loadedFrom(const void *address) {
    Dl_info info{};
    return dladdr(address, &info) && info.dli_fname ? info.dli_fname : "unknown";
}

int probeRuntime() {
    unsigned llvmMajor, llvmMinor, llvmPatch;
    LLVMGetVersion(&llvmMajor, &llvmMinor, &llvmPatch);
    int major, minor, length;
    char library[MPI_MAX_LIBRARY_VERSION_STRING];
    if (MPI_Get_version(&major, &minor) != MPI_SUCCESS ||
        MPI_Get_library_version(library, &length) != MPI_SUCCESS) {
        std::fputs("cannot query the loaded MPI library\n", stderr);
        return 1;
    }
    const std::string version(library, length);
    std::printf("%u %u %u %u\n%u.%u.%u\n%s\n%d.%d\n%s\n%s\n",
                LLVOS_GENERATION, LLVOS_RUNTIME, LLVOS_IMAGE, LLVOS_TRACE, llvmMajor, llvmMinor, llvmPatch,
                loadedFrom(reinterpret_cast<const void *>(&LLVMGetVersion)),
                major, minor, loadedFrom(reinterpret_cast<const void *>(&MPI_Get_version)),
                version.substr(0, version.find_first_of("\r\n")).c_str());
    return std::fflush(stdout) == 0 ? 0 : 1;
}

using namespace llvos::cpu;

struct Source {
    std::string path, entry;
    std::vector<std::string> libraries;
    std::vector<char *> launch;

    void parse(int argc, char **argv, bool broadcast) {
        launch.push_back(argv[0]);
        bool mode = false, positional = false;
        for (int i = 1; i < argc; ++i) {
            std::string opt = argv[i];
            if (!positional && opt == "--") { positional = true; continue; }
            if (positional || opt == "-" || opt.empty() || opt[0] != '-') {
                if (!path.empty() || opt.empty()) throw std::runtime_error("unexpected argument '" + opt + "'. Expected one .llo source");
                path = opt;
            } else if (opt == "--llvos-arg") {
                throw std::runtime_error(argumentHint);
            } else if (opt == "--llvos-broadcast" || opt == "--llvos-per-rank") {
                if (mode) throw std::runtime_error("choose one MPI input mode");
                mode = true;
            } else if (opt.rfind("--entry=", 0) == 0) {
                if (!entry.empty() || opt.size() == 8) throw std::runtime_error("expected one --entry=NAME");
                entry = opt.substr(8);
                if (entry[0] != '@') entry = "@" + entry;
            } else if (opt.rfind("--link-llvm=", 0) == 0) libraries.push_back(opt.substr(12));
            else if (opt != "--llvos-backend=cpu" && opt != "--jit-kind=orc") launch.push_back(argv[i]);
        }
        if (path == "-") {
            if (!broadcast) throw std::runtime_error("reading stdin requires --llvos-broadcast -");
        } else if (path.size() < 4 || path.compare(path.size() - 4, 4, ".llo"))
            throw std::runtime_error("a distributed source must be a .llo file");
    }

    std::string compile(Runtime &rt) const {
        std::ifstream file;
        if (path != "-") {
            file.open(path, std::ios::binary);
            if (!file) throw std::runtime_error("cannot open .llo source " + path);
        }
        std::istream &in = path == "-" ? std::cin : file;
        const std::string bytes(std::istreambuf_iterator<char>(in), {});
        if (in.bad()) throw std::runtime_error("cannot read .llo source " + path);
        return compileSource(rt, bytes, entry, linkLibraries(libraries));
    }
};

int execute(Runtime &rt, int argc, char **argv, bool broadcast, bool invalidTimeout) {
    Source source;
    std::string error, image, selection;
    try {
        if (invalidTimeout)
            throw std::runtime_error("LLVOS_MPI_START_TIMEOUT_SECONDS must be a positive integer");
        source.parse(argc, argv, broadcast);
        selection = source.entry + " " + std::to_string(source.libraries.size());
    } catch (const std::exception &e) { error = e.what(); }
    auto agreed = [&] {
        if (rt.unanimous(error.empty())) return true;
        if (!error.empty()) std::fprintf(stderr, "llvos-lli rank %d: %s\n", rt.rank, error.c_str());
        return false;
    };
    if (!agreed()) return 1;
    if (!rt.same(selection)) {
        if (!rt.rank) std::fputs("llvos-lli: inconsistent entry or library count across ranks\n", stderr);
        return 1;
    }
    if (!broadcast || !rt.rank) {
        auto start = Clock::now();
        try { image = source.compile(rt); }
        catch (const std::exception &e) { error = e.what(); }
        rt.timing.read = elapsed(start);
    }
    if (!agreed()) return 1;
    if (broadcast) {
        auto start = Clock::now();
        Word n = image.size();
        MPI_Bcast(&n, 1, MPI_UINT64_T, 0, rt.comm);
        if (!rt.prepare([&] { image.resize(n); })) {
            if (!rt.rank) std::fputs("llvos-lli: cannot allocate Image on every rank\n", stderr);
            return 1;
        }
        rt.broadcast(reinterpret_cast<Byte *>(image.data()), image.size(), 0);
        rt.timing.broadcast = elapsed(start);
    }
    return runImage(rt, static_cast<int>(source.launch.size()), source.launch.data(),
                    image.data(), image.size(), "llvos-lli");
}

} // namespace

int main(int argc, char **argv) {
    if (argc == 2 && std::string_view(argv[1]) == "--llvos-probe") return probeRuntime();
    bool broadcast = false, perRank = false;
    for (int i = 1; i < argc && std::string_view(argv[i]) != "--"; ++i) {
        broadcast |= std::string_view(argv[i]) == "--llvos-broadcast";
        perRank |= std::string_view(argv[i]) == "--llvos-per-rank";
    }
    std::optional<StartupDeadline> deadline;
    bool invalidTimeout = false;
    if (!broadcast && !perRank) {
        int seconds = defaultTimeout;
        if (const char *value = std::getenv("LLVOS_MPI_START_TIMEOUT_SECONDS")) {
            const auto end = value + std::char_traits<char>::length(value);
            const auto parsed = std::from_chars(value, end, seconds);
            invalidTimeout = parsed.ec != std::errc{} || parsed.ptr != end || seconds <= 0;
        }
        try { deadline.emplace(argc > 1 ? argv[1] : "-", invalidTimeout ? defaultTimeout : seconds); }
        catch (const std::system_error &e) {
            std::fprintf(stderr, "llvos-lli: cannot monitor MPI startup: %s\n", e.what());
            return 1;
        }
    }
    int provided = 0;
    auto start = llvos::cpu::Clock::now();
    MPI_Init_thread(&argc, &argv, MPI_THREAD_FUNNELED, &provided);
    llvos::cpu::Runtime rt(MPI_COMM_WORLD);
    rt.timing.init = llvos::cpu::elapsed(start);
    const bool same = rt.same(broadcast ? "broadcast" : "per-rank");
    deadline.reset();
    int status = 1;
    if (!same) {
        if (!rt.rank) std::fputs("llvos-lli: inconsistent input modes across ranks\n", stderr);
    } else if (!rt.unanimous(provided >= MPI_THREAD_FUNNELED)) {
        if (!rt.rank) std::fputs("llvos-lli: MPI_THREAD_FUNNELED unavailable\n", stderr);
    } else status = execute(rt, argc, argv, broadcast, invalidTimeout);
    MPI_Finalize();
    return status;
}
