#include "Jit.hpp"
#include "Launch.hpp"
#include <lean/lean.h>
#include <llvm-c/Core.h>
#include <algorithm>
#include <array>
#include <charconv>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <dlfcn.h>
#include <fcntl.h>
#include <fstream>
#include <unistd.h>
#ifdef __APPLE__
#include <sys/sysctl.h>
#endif

extern "C" {
lean_object *runtime_initialize_llvos_LLVOS_Launcher(uint8_t);
lean_object *llvos_configure_args(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *);
lean_object *llvos_specialize(lean_object *, lean_object *, uint32_t, uint32_t, uint64_t);
}

namespace llvos {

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
    std::printf("%u\n%u.%u.%u\n%s\n%d.%d\n%s\n%s\n",
                static_cast<unsigned>(adapterVersion), llvmMajor, llvmMinor, llvmPatch,
                loadedFrom(reinterpret_cast<const void *>(&LLVMGetVersion)),
                major, minor, loadedFrom(reinterpret_cast<const void *>(&MPI_Get_version)),
                version.substr(0, version.find_first_of("\r\n")).c_str());
    return std::fflush(stdout) == 0 ? 0 : 1;
}

std::string World::discoverShared(bool hostLimit, bool usesShared) {
    boundedHost = hostLimit;
    if (!usesShared && !hostLimit) return "[]";
    mpi(MPI_Comm_split_type(MPI_COMM_WORLD, MPI_COMM_TYPE_SHARED, rank, MPI_INFO_NULL, &shared));
    int count = 0;
    mpi(MPI_Comm_size(shared, &count));
    std::vector<int> local(count);
    mpi(MPI_Allgather(&rank, 1, MPI_INT, local.data(), 1, MPI_INT, shared));
    for (int i = 0; i < count; ++i) sharedRanks.emplace(local[i], i);
    std::vector<int> domains(size);
    mpi(MPI_Allgather(local.data(), 1, MPI_INT, domains.data(), 1, MPI_INT, MPI_COMM_WORLD));
    std::string result = "[";
    for (int leader : domains) {
        if (result.size() != 1) result += ',';
        result += std::to_string(leader);
    }
    return result + "]";
}

void World::releaseShared() {
    if (shared == MPI_COMM_NULL) return;
    mpi(MPI_Comm_free(&shared));
    lifetimeTrace.event("comm-free", 0, 0, shared == MPI_COMM_NULL);
    sharedRanks.clear();
}

// Distinguish a missing option from an explicitly empty value. The Lean
// parser is shared with reference execution and replay.
static lean_object *option(const char *text) {
    if (!text) return lean_box(0);
    auto some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, lean_mk_string(text));
    return some;
}

static void initializeEmbedded() {
    auto init = runtime_initialize_llvos_LLVOS_Launcher(1);
    lean_io_mark_end_initialization();
    if (lean_io_result_is_error(init)) {
        lean_io_result_show_error(init);
        lean_dec_ref(init);
        throw std::runtime_error("Lean initialization failed");
    }
    lean_dec_ref(init);
}

static void configure(Program &program, const char *hostLimit, const std::vector<std::string> &arguments) {
    if (arguments.empty() && !program.isTemplate() &&
        !hostLimit && !std::getenv("LLVOS_PLACEMENT") && !std::getenv("LLVOS_WINDOW_DISABLE"))
        return;
    // v0.1.x never probes, initializes or runs on a GPU. Reject a forced
    // device route inside the input vote, even if requested on one rank.
    bool selected = false;
    for (const auto &arg : arguments) {
        if (arg.rfind("--llvos-backend=", 0) != 0) continue;
        if (selected) throw std::runtime_error("duplicate --llvos-backend");
        selected = true;
        if (arg != "--llvos-backend=cpu")
            throw std::runtime_error(arg + " unavailable: v0.1.x is CPU-only. Use offline device emission");
    }
    auto args = lean_mk_empty_array();
    for (const auto &arg : arguments)
        if (arg != "--llvos-backend=cpu") args = lean_array_push(args, lean_mk_string(arg.c_str()));
    auto value = llvos_configure_args(lean_mk_string(program.image.c_str()), option(std::getenv("LLVOS_PLACEMENT")),
                                      option(hostLimit), option(std::getenv("LLVOS_WINDOW_DISABLE")), args);
    program.image = lean_string_cstr(value);
    lean_dec_ref(value);
}

static std::string specialize(const World &world, const std::string &domains,
                              const std::string &image) {
    Word budget = UINT64_MAX;
    if (const char *s = std::getenv("LLVOS_ARENA_LIMIT_BYTES")) {
        const auto end = s + std::strlen(s);
        const auto parsed = std::from_chars(s, end, budget);
        if (parsed.ec != std::errc{} || parsed.ptr != end)
            throw std::runtime_error("invalid LLVOS_ARENA_LIMIT_BYTES");
    }
    // The exported Lean function takes ownership of both strings.
    auto value = llvos_specialize(lean_mk_string(image.c_str()), lean_mk_string(domains.c_str()),
                                  world.size, world.rank, budget);
    std::string ir(lean_string_cstr(value));
    lean_dec_ref(value);
    if (ir.compare(0, 7, "error: ") == 0) throw std::runtime_error(ir.substr(7));
    return ir;
}

static bool unanimous(bool local) {
    const int ready = local;
    int everyone = 0;
    mpi(MPI_Allreduce(&ready, &everyone, 1, MPI_INT, MPI_MIN, MPI_COMM_WORLD));
    return everyone != 0;
}

// This fixed startup protocol must precede even the image-dependent
// shared-communicator split. Compare the complete global image, never local
// LLVM modules. A mismatching rank still participates in every broadcast.
static bool exchangeImage(const World &world, Program &program, bool broadcast, bool windows,
                          bool protocol, bool lifetime, bool hosts) {
    constexpr Word optimize = 32, distribute = 64, extended = 0xff00;
    const Word policy = program.policy == Policy::O2 ? optimize : static_cast<Word>(program.policy) << 8;
    auto &image = program.image;
    // Receivers derive shared-memory requirements from the verified image
    // before the second vote. They cannot know the flag during distribution.
    const Word flags = static_cast<Word>(!broadcast && program.shared) | (windows ? 2 : 0) |
                       (protocol ? 4 : 0) | (lifetime ? 8 : 0) | (hosts ? 16 : 0) |
                       policy | (broadcast ? distribute : 0);
    const std::array<Word, 3> local = {adapterVersion, flags, image.size()};
    auto header = local;
    mpi(MPI_Bcast(header.data(), 3, MPI_UINT64_T, 0, MPI_COMM_WORLD));
    bool same = header == local;
    // The initial broadcast carries the unconfigured image. Receivers
    // do not know its length or policy. If modes disagree, all ranks
    // still drain the same chunks and take the same first vote.
    const bool receive = broadcast && world.rank != 0;
    if (receive) {
        same = header[0] == adapterVersion && (header[1] & ~(optimize | extended)) == flags;
        const Word code = (header[1] & extended) >> 8;
        program.policy = (header[1] & optimize) ? Policy::O2 : static_cast<Policy>(code);
        if (code && ((header[1] & optimize) || program.policy == Policy::O2)) same = false;
        try { spec(program.policy); }
        catch (const std::runtime_error &) { same = false; }
        if (same) {
            try { image.resize(header[2]); }
            catch (const std::exception &) { same = false; }
        }
    }
    std::array<char, 16384> buffer;
    for (Word offset = 0; offset < header[2];) {
        const auto length = std::min<Word>(header[2] - offset, buffer.size());
        if (world.rank == 0) std::memcpy(buffer.data(), image.data() + offset, length);
        mpi(MPI_Bcast(buffer.data(), static_cast<int>(length), MPI_BYTE, 0, MPI_COMM_WORLD));
        if (same && receive)
            std::memcpy(image.data() + offset, buffer.data(), length);
        else if (same && std::memcmp(buffer.data(), image.data() + offset, length) != 0)
            same = false;
        offset += length;
    }
    return same;
}

// A boot identifier distinguishes kernels even when ranks have different
// network aliases. Collect it only for explicit host qualification.
static std::string bootId() {
#ifdef __linux__
    std::ifstream file("/proc/sys/kernel/random/boot_id");
    std::string value;
    if (std::getline(file, value)) return value;
#elif defined(__APPLE__)
    char id[64] = {};
    size_t n = sizeof id;
    if (sysctlbyname("kern.bootsessionuuid", id, &n, nullptr, 0) == 0)
        return std::string(id, strnlen(id, sizeof id));
#endif
    return {};
}

static void observeHost(RankTrace &profile) {
    char name[256] = {};
    if (gethostname(name, sizeof name) != 0 || name[sizeof name - 1])
        throw std::runtime_error("cannot read OS host name");
    char processor[MPI_MAX_PROCESSOR_NAME];
    char library[MPI_MAX_LIBRARY_VERSION_STRING];
    int length;
    mpi(MPI_Get_processor_name(processor, &length));
    profile.text("processor", std::string(processor, length));
    profile.text("hostname", name);
    const auto boot = bootId();
    if (boot.empty()) throw std::runtime_error("host tracing requires a kernel boot ID");
    profile.text("boot", boot);
    mpi(MPI_Get_library_version(library, &length));
    const std::string version(library, length);
    profile.text("library", version.substr(0, version.find_first_of("\r\n")));
    const char *provider = std::getenv("FI_PROVIDER");
    profile.text("fi-provider", provider ? provider : "");
}

static int run(World &world, Jit &jit, int provided, std::thread::id owner, const Launch &input,
               double mpiInitMs) {
    using Clock = std::chrono::steady_clock;
    mpi(MPI_Comm_set_errhandler(MPI_COMM_WORLD, MPI_ERRORS_RETURN));
    mpi(MPI_Comm_rank(MPI_COMM_WORLD, &world.rank));
    mpi(MPI_Comm_size(MPI_COMM_WORLD, &world.size));
    const char *flag = std::getenv("LLVOS_TRACE");
    world.trace = flag && std::strcmp(flag, "1") == 0;
    int major, minor;
    mpi(MPI_Get_version(&major, &minor));
    if (world.trace && world.rank == 0) {
        char version[MPI_MAX_LIBRARY_VERSION_STRING];
        int length;
        mpi(MPI_Get_library_version(version, &length));
        std::fprintf(stderr, "LLVOS MPI %d.%d size=%d %.*s\n", major, minor, world.size,
                     static_cast<int>(std::strcspn(version, "\n")), version);
    }

    if (!unanimous(major == 5 && minor == 0 && provided >= MPI_THREAD_FUNNELED)) {
        if (world.rank == 0)
            std::fprintf(stderr, "LLVOS requires MPI standard 5.0 and MPI_THREAD_FUNNELED\n");
        return 2;
    }
    const char *directory = std::getenv("LLVOS_WINDOW_TRACE");
    const char *protocolDirectory = std::getenv("LLVOS_PROTOCOL_TRACE");
    const char *lifetimeDirectory = std::getenv("LLVOS_LIFETIME_TRACE");
    const char *hostDirectory = std::getenv("LLVOS_HOST_TRACE");
    const bool windows = directory && *directory;
    const bool protocol = protocolDirectory && *protocolDirectory;
    const bool lifetime = lifetimeDirectory && *lifetimeDirectory;
    const bool hosts = hostDirectory && *hostDirectory;
    const char *hostLimit = std::getenv("LLVOS_HOST_LIMIT_BYTES");
    const auto reading = Clock::now();
    Program program;
    try {
        if (!input.broadcast || world.rank == 0) {
            program = input.load();
            spec(program.policy);
            if (input.check) input.check(program);
            else initializeEmbedded();
        }
    } catch (const std::exception &e) {
        program.image = "error: ";
        if (input.file) program.image += std::string(input.file) + ": ";
        program.image += e.what();
    }
    const auto &image = program.image;
    auto agree = [&](bool distributing) {
        const bool same = exchangeImage(world, program, distributing, windows, protocol, lifetime, hosts);
        if (!unanimous(same)) {
            if (program.startsWith("error: "))
                std::fprintf(stderr, "LLVOS rank %d input %s\n", world.rank, image.c_str());
            else if (!same && input.file)
                std::fprintf(stderr, "LLVOS rank %d: %s: input or launch settings differ from rank 0\n",
                             world.rank, input.file);
            if (world.rank == 0) {
                std::fprintf(stderr, "LLVOS inconsistent global program, launch options, adapter ABI or trace mode across ranks\n");
                if (program.isBinding())
                    std::fprintf(stderr, "Check that every rank supplies the same --llvos-arg name and value.\n");
                if (input.file && !input.broadcast)
                    std::fprintf(stderr, "Check each local copy or use --llvos-broadcast if rank 0 has the input.\n");
            }
            return false;
        }
        if (!program.startsWith("error: ")) return true;
        if (!world.rank)
            std::fprintf(stderr, "LLVOS %s %s\n", input.file ? "rank 0 input" : "launch", image.c_str());
        return false;
    };
    const auto distribution = Clock::now();
    if (input.broadcast && !agree(true)) return 2;
    const auto validation = Clock::now();
    auto binding = validation, bound = validation;
    try {
        if (!program.startsWith("error: ")) {
            if (input.broadcast && world.rank != 0) input.check(program);
            binding = Clock::now();
            configure(program, hostLimit, input.arguments);
            bound = Clock::now();
        }
    } catch (const std::exception &e) {
        program.image = std::string("error: ") + e.what();
    }
    // Even an invalid option on one rank must enter the agreement protocol.
    if (!agree(false)) return 2;
    int mainThread = 0;
    if (lifetime) mpi(MPI_Is_thread_main(&mainThread));
    const auto domains = world.discoverShared(hostLimit != nullptr, program.shared);
    Word runId = 0;
    if (windows || protocol || lifetime || hosts) {
        if (!world.rank)
            runId = static_cast<Word>(std::chrono::system_clock::now().time_since_epoch().count());
        mpi(MPI_Bcast(&runId, 1, MPI_UINT64_T, 0, MPI_COMM_WORLD));
    }
    Entry entry = nullptr;
    auto &life = world.lifetimeTrace;
    Clock::time_point preparing, specialized;
    try {
        // The file header needs the agreed image, run ID and observed
        // domain map. Retain the startup observations until then.
        if (lifetime) {
            life.open(RankTrace::Kind::lifetime, lifetimeDirectory, world.size, world.rank,
                      runId, domains, image.c_str());
            const unsigned level = provided == MPI_THREAD_FUNNELED ? 1 :
                                   provided == MPI_THREAD_SERIALIZED ? 2 :
                                   provided == MPI_THREAD_MULTIPLE ? 3 : 0;
            life.event("init", 0, 0, major, minor, level,
                       owner == std::this_thread::get_id(), mainThread != 0);
            if (world.shared != MPI_COMM_NULL)
                life.event("comm-open", 0, 0, world.sharedRanks.begin()->first, world.sharedRanks.size());
        }
        if (hosts) {
            world.hostTrace.open(RankTrace::Kind::host, hostDirectory, world.size, world.rank,
                                 runId, domains, image.c_str());
            observeHost(world.hostTrace);
        }
        if (windows)
            world.windowTrace.open(RankTrace::Kind::window, directory, world.size, world.rank,
                                   runId, domains, image.c_str());
        if (protocol)
            world.protocolTrace.open(RankTrace::Kind::protocol, protocolDirectory, world.size,
                                     world.rank, runId, domains, image.c_str());
        preparing = Clock::now();
        auto ir = specialize(world, domains, image);
        specialized = Clock::now();
        entry = jit.prepare(ir, program, world, domains);
        if (world.trace) std::fprintf(stderr, "LLVOS JIT rank=%d policy=%s\n",
                                     world.rank, spec(program.policy).name);
    } catch (const std::exception &e) {
        std::fprintf(stderr, "LLVOS rank %d preparation failed: %s\n", world.rank, e.what());
    }
    const auto prepared = Clock::now();
    if (jit.live()) life.event("jit-open", 0, 0);
    const bool ready = unanimous(entry != nullptr);
    life.event("ready", 0, 0, entry != nullptr, ready);
    if (!ready) {
        // The vote failed. There is no runtime or user resource on any rank.
        life.event("drain", 0, 0, 0, 0, 0, 0, 0);
        return 2;
    }
    const auto running = Clock::now();
    {
        Runtime runtime(world);
        runtime.execute(entry);
        if (runtime.flow.rejected) return 2;
    }
    const auto finished = Clock::now();
    const char *timing = std::getenv("LLVOS_TIMING");
    if (timing && std::strcmp(timing, "1") == 0) {
        const auto ms = [](auto a, auto b) {
            return std::chrono::duration<double, std::milli>(b - a).count();
        };
        std::fprintf(stderr, "LLVOS phases rank=%d mpi_init_ms=%.6f bind_ms=%.6f specialize_ms=%.6f\n",
                     world.rank, mpiInitMs, ms(binding, bound), ms(preparing, specialized));
        std::fprintf(stderr, "LLVOS timing rank=%d read_ms=%.6f broadcast_ms=%.6f "
                     "admission_ms=%.6f jit_ms=%.6f execute_ms=%.6f\n", world.rank,
                     ms(reading, distribution), input.broadcast ? ms(distribution, validation) : 0.,
                     ms(validation, preparing), ms(preparing, prepared), ms(running, finished));
    }
    return 0;
}

} // namespace llvos

int llvos::launch(int argc, char **argv, const Launch &input) {
    // MPI may reuse descriptor 1 during initialization if the caller closed it.
    const bool stdoutOpen = fcntl(STDOUT_FILENO, F_GETFD) >= 0;
    int provided;
    const auto owner = std::this_thread::get_id();
    const auto start = std::chrono::steady_clock::now();
    if (MPI_Init_thread(&argc, &argv, MPI_THREAD_FUNNELED, &provided) != MPI_SUCCESS) return 1;
    const double initMs = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start).count();
    // The launcher holds the sole finalization right. Runtime resources and
    // worker threads die before shutdown. JIT code stays valid through it.
    llvos::Jit jit;
    llvos::World world;
    world.stdoutOpen = stdoutOpen;
    auto &life = world.lifetimeTrace;
    int status;
    try {
        status = llvos::run(world, jit, provided, owner, input, initMs);
        world.releaseShared();
        if (life) {
            int mainThread = 0;
            llvos::mpi(MPI_Is_thread_main(&mainThread));
            life.event("finalize", 0, 0, owner == std::this_thread::get_id(), mainThread != 0,
                       jit.live());
        }
    } catch (const std::exception &e) {
        llvos::fatal(e.what());
    }
    if (MPI_Finalize() != MPI_SUCCESS) return 1;
    // After successful finalization report failures without calling MPI.
    try {
        life.event("finalized", 0, 0, owner == std::this_thread::get_id());
        if (jit.live()) {
            if (!jit.dispose()) return 1;
            life.event("jit-free", 0, 0);
        }
        bool ok = life.finish();
        ok = world.hostTrace.finish() && ok;
        if (status == 0) {
            ok = world.windowTrace.finish() && ok;
            ok = world.protocolTrace.finish() && ok;
        }
        if (!ok) throw std::runtime_error("failed to finish rank trace");
    } catch (const std::exception &e) {
        std::fprintf(stderr, "LLVOS rank %d after finalization: %s\n", world.rank, e.what());
        return 1;
    }
    return status;
}
