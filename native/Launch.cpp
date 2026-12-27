#include "Jit.hpp"
#include <lean/lean.h>
#include <algorithm>
#include <array>
#include <charconv>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <fstream>
#include <unistd.h>
#ifdef __APPLE__
#include <sys/sysctl.h>
#endif

extern "C" {
extern const char llvos_image[];
extern const int llvos_shared;
lean_object *runtime_initialize_llvos_LLVOS_Specialize(uint8_t);
lean_object *llvos_configure(lean_object *, lean_object *, lean_object *, lean_object *);
lean_object *llvos_specialize(lean_object *, lean_object *, uint32_t, uint32_t, uint64_t);
}

namespace llvos {

std::string World::discoverShared(bool hostLimit) {
    boundedHost = hostLimit;
    if (!llvos_shared && !hostLimit) return "[]";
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

static std::string configure(const char *hostLimit) {
    auto init = runtime_initialize_llvos_LLVOS_Specialize(1);
    lean_io_mark_end_initialization();
    if (lean_io_result_is_error(init)) {
        lean_io_result_show_error(init);
        lean_dec_ref(init);
        throw std::runtime_error("Lean initialization failed");
    }
    lean_dec_ref(init);
    if (!hostLimit && !std::getenv("LLVOS_PLACEMENT") && !std::getenv("LLVOS_WINDOW_DISABLE"))
        return llvos_image;
    auto value = llvos_configure(lean_mk_string(llvos_image), option(std::getenv("LLVOS_PLACEMENT")),
                                 option(hostLimit), option(std::getenv("LLVOS_WINDOW_DISABLE")));
    std::string image(lean_string_cstr(value));
    lean_dec_ref(value);
    return image;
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
static bool sameImage(const World &world, const std::string &image, bool windows,
                      bool protocol, bool lifetime, bool hosts) {
    constexpr Word adapterVersion = 6;
    const Word flags = static_cast<Word>(llvos_shared) | (windows ? 2 : 0) |
                       (protocol ? 4 : 0) | (lifetime ? 8 : 0) | (hosts ? 16 : 0);
    const std::array<Word, 3> local = {adapterVersion, flags, image.size()};
    auto header = local;
    mpi(MPI_Bcast(header.data(), 3, MPI_UINT64_T, 0, MPI_COMM_WORLD));
    bool same = header == local;
    std::array<char, 16384> buffer;
    for (Word offset = 0; offset < header[2];) {
        const auto length = std::min<Word>(header[2] - offset, buffer.size());
        if (world.rank == 0) std::memcpy(buffer.data(), image.data() + offset, length);
        mpi(MPI_Bcast(buffer.data(), static_cast<int>(length), MPI_BYTE, 0, MPI_COMM_WORLD));
        if (same && std::memcmp(buffer.data(), image.data() + offset, length) != 0)
            same = false;
        offset += length;
    }
    return unanimous(same);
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

static int run(World &world, Jit &jit, int provided, std::thread::id owner) {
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
    std::string image;
    try {
        image = configure(hostLimit);
    } catch (const std::exception &e) {
        image = std::string("error: ") + e.what();
    }
    // Even an invalid option on one rank must enter the agreement protocol.
    if (!sameImage(world, image, windows, protocol, lifetime, hosts)) {
        if (world.rank == 0)
            std::fprintf(stderr, "LLVOS inconsistent global program, launch options, adapter ABI or trace mode across ranks\n");
        return 2;
    }
    if (image.compare(0, 7, "error: ") == 0) {
        if (!world.rank) std::fprintf(stderr, "LLVOS launch %s\n", image.c_str());
        return 2;
    }
    int mainThread = 0;
    if (lifetime) mpi(MPI_Is_thread_main(&mainThread));
    const auto domains = world.discoverShared(hostLimit != nullptr);
    Word runId = 0;
    if (windows || protocol || lifetime || hosts) {
        if (!world.rank)
            runId = static_cast<Word>(std::chrono::system_clock::now().time_since_epoch().count());
        mpi(MPI_Bcast(&runId, 1, MPI_UINT64_T, 0, MPI_COMM_WORLD));
    }
    Entry entry = nullptr;
    auto &life = world.lifetimeTrace;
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
        entry = jit.prepare(specialize(world, domains, image));
    } catch (const std::exception &e) {
        std::fprintf(stderr, "LLVOS rank %d preparation failed: %s\n", world.rank, e.what());
    }
    if (jit.live()) life.event("jit-open", 0, 0);
    const bool ready = unanimous(entry != nullptr);
    life.event("ready", 0, 0, entry != nullptr, ready);
    if (!ready) {
        // The vote failed. There is no runtime or user resource on any rank.
        life.event("drain", 0, 0, 0, 0, 0, 0, 0);
        return 2;
    }
    Runtime runtime(world);
    runtime.execute(entry);
    return 0;
}

} // namespace llvos

int main(int argc, char **argv) {
    // MPI may reuse descriptor 1 during initialization if the caller closed it.
    const bool stdoutOpen = fcntl(STDOUT_FILENO, F_GETFD) >= 0;
    int provided;
    const auto owner = std::this_thread::get_id();
    if (MPI_Init_thread(&argc, &argv, MPI_THREAD_FUNNELED, &provided) != MPI_SUCCESS) return 1;
    // The launcher holds the sole finalization right. Runtime resources and
    // worker threads die before shutdown. JIT code stays valid through it.
    llvos::Jit jit;
    llvos::World world;
    world.stdoutOpen = stdoutOpen;
    auto &life = world.lifetimeTrace;
    int status;
    try {
        status = llvos::run(world, jit, provided, owner);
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
