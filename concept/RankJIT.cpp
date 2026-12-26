// Only for the trusted modules produced by this experiment.
#include <mpi.h>
#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/IRReader.h>
#include <llvm-c/LLJIT.h>
#include <llvm-c/Target.h>
#include <cinttypes>
#include <cstdio>
#include <cstdlib>
#include <future>
#include <map>
#include <string>

using Worker = uint64_t (*)(uint64_t);
using Spawn = void (*)(uint64_t, Worker, uint64_t);
using Wait = void (*)(uint64_t);
using Boot = void (*)(Spawn, Wait);

static int rank;
static std::map<uint64_t, std::future<uint64_t>> running;

[[noreturn]] static void fail(const char *message) {
    std::fprintf(stderr, "rank %d: %s\n", rank, message);
    MPI_Abort(MPI_COMM_WORLD, 1);
    std::abort();
}

static void check(LLVMErrorRef error) {
    if (error) fail(LLVMGetErrorMessage(error));
}

// A process instance is identified by (rank, spawn site) in this straight-line test.
static void spawn(uint64_t site, Worker worker, uint64_t arg) {
    if (running.count(site)) fail("duplicate spawn");
    running.emplace(site, std::async(std::launch::async, worker, arg));
}

static void joinGroup(uint64_t site) {
    auto it = running.find(site);
    if (it != running.end()) {
        auto result = it->second.get();
        running.erase(it);
        std::printf("rank=%d site=%" PRIu64 " result=%" PRIu64 "\n", rank, site, result);
        std::fflush(stdout);
    }
    // All modules have the same wait sequence, including nonparticipants.
    MPI_Barrier(MPI_COMM_WORLD);
}

int main(int argc, char **argv) {
    int provided, size;
    MPI_Init_thread(&argc, &argv, MPI_THREAD_FUNNELED, &provided);
    MPI_Comm_rank(MPI_COMM_WORLD, &rank);
    MPI_Comm_size(MPI_COMM_WORLD, &size);
    if (provided < MPI_THREAD_FUNNELED) fail("need MPI_THREAD_FUNNELED");
    if (argc != 2) fail("expected a module directory");

    if (LLVMInitializeNativeTarget() || LLVMInitializeNativeAsmPrinter())
        fail("cannot initialize native target");
    LLVMOrcLLJITRef jit;
    check(LLVMOrcCreateLLJIT(&jit, nullptr));
    auto ctx = LLVMContextCreate();
    auto path = std::string(argv[1]) + "/rank-" + std::to_string(rank) + ".ll";
    LLVMMemoryBufferRef buffer;
    LLVMModuleRef module;
    char *message = nullptr;
    if (LLVMCreateMemoryBufferWithContentsOfFile(path.c_str(), &buffer, &message) ||
        LLVMParseIRInContext(ctx, buffer, &module, &message) ||
        LLVMVerifyModule(module, LLVMReturnStatusAction, &message))
        fail(message);
    LLVMDisposeMessage(message);
    auto safe = LLVMOrcCreateNewThreadSafeContextFromLLVMContext(ctx);
    auto tsm = LLVMOrcCreateNewThreadSafeModule(module, safe);
    LLVMOrcDisposeThreadSafeContext(safe);
    check(LLVMOrcLLJITAddLLVMIRModule(jit, LLVMOrcLLJITGetMainJITDylib(jit), tsm));
    LLVMOrcExecutorAddress address;
    auto entry = "boot_" + std::to_string(size) + "_" + std::to_string(rank);
    check(LLVMOrcLLJITLookup(jit, &address, entry.c_str()));
    reinterpret_cast<Boot>(address)(spawn, joinGroup);
    if (!running.empty()) fail("unjoined process");
    check(LLVMOrcDisposeLLJIT(jit));
    MPI_Finalize();
}
