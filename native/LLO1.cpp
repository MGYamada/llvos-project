// CPU runner for checked LLO 1 Images. Only generated code receives
// callbacks. There is no path from input LLVM text to native execution.
#include "LLO1ABI.h"
#include <lean/lean.h>
#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/IRReader.h>
#include <llvm-c/LLJIT.h>
#include <llvm-c/Target.h>
#include <llvm-c/Transforms/PassBuilder.h>
#include <mpi.h>
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

extern "C" {
lean_object *runtime_initialize_llvos_LLVOS_LLO1_Execute(uint8_t);
lean_object *llvos_llo1_prepare(lean_object *, uint32_t, uint32_t, lean_object *);
}

namespace {
using Word = uint64_t;
using Kernel = Word (*)(Word index, Word length, Word old);
int rank, ranks;
std::vector<int> placement;
const char *failure = nullptr;

bool unanimous(bool ok) {
    int local = ok, all = 0;
    MPI_Allreduce(&local, &all, 1, MPI_INT, MPI_MIN, MPI_COMM_WORLD);
    return all;
}

// No rank starts a different program or takes a different collective path.
// Vote on sizes before transferring anything, then compare bounded chunks.
bool same(const std::string &local) {
    Word length = local.size();
    MPI_Bcast(&length, 1, MPI_UINT64_T, 0, MPI_COMM_WORLD);
    if (!unanimous(length == local.size())) return false;
    std::array<char, 4096> bytes;
    bool match = true;
    for (size_t i = 0; i < length; i += bytes.size()) {
        auto n = std::min(bytes.size(), local.size() - i);
        if (!rank) std::copy_n(local.data() + i, n, bytes.data());
        MPI_Bcast(bytes.data(), static_cast<int>(n), MPI_BYTE, 0, MPI_COMM_WORLD);
        match &= std::equal(bytes.data(), bytes.data() + n, local.data() + i);
    }
    return unanimous(match);
}

void configure(size_t count, const char *option) {
    if (!option) return;
    const auto end = option + std::char_traits<char>::length(option);
    for (;;) {
        int id = -1;
        auto r = std::from_chars(option, end, id);
        if (r.ec != std::errc{} || id < 0 || id >= ranks || placement.size() >= count)
            throw std::runtime_error("invalid LLVOS_PLACEMENT");
        placement.push_back(id);
        if (r.ptr == end) break;
        if (*r.ptr != ',') throw std::runtime_error("invalid LLVOS_PLACEMENT");
        option = r.ptr + 1;
    }
    if (placement.size() != count) throw std::runtime_error("placement length differs from system count");
}

int host(Word pid) { return placement.empty() ? static_cast<int>(pid % ranks) : placement[pid]; }

struct Block {
    Word first;
    std::vector<Word> values;
    std::vector<Word> pending;
};

struct Slice {
    Word length, processes;
    std::vector<Block> blocks;
    bool failed = false;
};

// Balanced contiguous logical partitions. Only locally owned data is allocated.
Slice *allocate(Word processes, Word first, Word step, Word length, Word initial) noexcept {
    if (failure) return nullptr;
    std::unique_ptr<Slice> slice;
    if (length && length < (Word{1} << 60)) {
        try {
            slice.reset(new Slice{length, processes, {}});
            const Word q = length / processes, r = length % processes;
            const Word stride = placement.empty() ? step : 1;
            for (Word p = placement.empty() ? first : 0; p < std::min(processes, length); p += stride) {
                if (placement.empty() || host(p) == rank)
                    slice->blocks.push_back({q*p + std::min(p, r), std::vector<Word>(q + (p < r), initial), {}});
            }
        } catch (...) { slice.reset(); }
    }
    if (!unanimous(bool(slice))) {
        failure = "invalid length or allocation failed";
        return nullptr;
    }
    return slice.release();
}

// The exclusive loan guarantees only one pending ticket per slice. A
// completed computation cannot publish values until the corresponding wait.
Slice *launch(Kernel kernel, Slice *s) noexcept {
    if (failure) return nullptr;
    try {
        for (auto &b : s->blocks) {
            b.pending.resize(b.values.size());
            for (size_t i = 0; i < b.values.size(); ++i)
                b.pending[i] = kernel(b.first + i, s->length, b.values[i]);
        }
    } catch (...) { s->failed = true; }
    return s;
}

void waitTicket(Slice *s) noexcept {
    if (failure) return;
    if (!unanimous(!s->failed)) {
        failure = "kernel failed at wait";
        return;
    }
    for (auto &b : s->blocks) b.values.swap(b.pending);
}

Word load(Slice *s, Word index) noexcept {
    if (failure) return 0;
    if (index >= s->length) {
        failure = "entry load out of bounds";
        return 0;
    }
    const Word q = s->length / s->processes, r = s->length % s->processes;
    const Word split = (q + 1) * r;
    const Word pid = index < split ? index / (q + 1) : r + (index - split) / q;
    const int owner = host(pid);
    Word result = 0;
    if (rank == owner) {
        auto it = std::upper_bound(s->blocks.begin(), s->blocks.end(), index,
            [](Word i, const Block &b) { return i < b.first; });
        const auto &b = *std::prev(it);
        result = b.values[index - b.first];
    }
    MPI_Bcast(&result, 1, MPI_UINT64_T, owner, MPI_COMM_WORLD);
    return result;
}

void release(Slice *s) noexcept { delete s; }
using Entry = Word (*)(decltype(&allocate), decltype(&launch), decltype(&waitTicket),
                       decltype(&load), decltype(&release));

void check(LLVMErrorRef err) {
    if (!err) return;
    char *why = LLVMGetErrorMessage(err);
    std::string reason(why);
    LLVMDisposeErrorMessage(why);
    throw std::runtime_error(reason);
}

void verify(LLVMModuleRef module) {
    char *why = nullptr;
    if (LLVMVerifyModule(module, LLVMReturnStatusAction, &why)) {
        std::string message(why);
        LLVMDisposeMessage(why);
        throw std::runtime_error(message);
    }
    LLVMDisposeMessage(why);
}

struct Jit {
    LLVMOrcLLJITRef engine = nullptr;
    ~Jit() {
        if (engine)
            if (auto err = LLVMOrcDisposeLLJIT(engine)) LLVMConsumeError(err);
    }

    Entry compile(const std::string &ir, bool optimize) {
        if (LLVMInitializeNativeTarget() || LLVMInitializeNativeAsmPrinter())
            throw std::runtime_error("cannot initialize LLVM target");
        check(LLVMOrcCreateLLJIT(&engine, nullptr));
        std::unique_ptr<LLVMOpaqueContext, decltype(&LLVMContextDispose)>
            ctx(LLVMContextCreate(), LLVMContextDispose);
        auto buf = LLVMCreateMemoryBufferWithMemoryRange(ir.c_str(), ir.size(), "LLO1", 1);
        char *why = nullptr;
        LLVMModuleRef raw = nullptr;
        bool failed = LLVMParseIRInContext2(ctx.get(), buf, &raw, &why);
        LLVMDisposeMemoryBuffer(buf);
        if (failed) {
            std::string message(why);
            LLVMDisposeMessage(why);
            throw std::runtime_error(message);
        }
        std::unique_ptr<LLVMOpaqueModule, decltype(&LLVMDisposeModule)> mod(raw, LLVMDisposeModule);
        LLVMSetTarget(raw, LLVMOrcLLJITGetTripleString(engine));
        LLVMSetDataLayout(raw, LLVMOrcLLJITGetDataLayoutStr(engine));
        verify(raw);
        if (optimize) {
            auto options = LLVMCreatePassBuilderOptions();
            auto err = LLVMRunPasses(raw, "default<O2>", nullptr, options);
            LLVMDisposePassBuilderOptions(options);
            check(err);
            verify(raw);
        }
        auto safe = LLVMOrcCreateNewThreadSafeContextFromLLVMContext(ctx.release());
        auto owned = LLVMOrcCreateNewThreadSafeModule(mod.release(), safe);
        LLVMOrcDisposeThreadSafeContext(safe);
        check(LLVMOrcLLJITAddLLVMIRModule(engine, LLVMOrcLLJITGetMainJITDylib(engine), owned));
        LLVMOrcExecutorAddress address = 0;
        check(LLVMOrcLLJITLookup(engine, &address, LLVOS_ENTRY_NAME));
        return reinterpret_cast<Entry>(address);
    }
};

int run(int argc, char **argv) {
    Jit jit;
    Entry entry = nullptr;
    bool scalar = false;
    std::string image, args, error;
    const auto map = std::getenv("LLVOS_PLACEMENT");
    try {
        if (argc < 2) throw std::runtime_error("usage: llvos-image IMAGE [-O0|-O2] [--llvos-arg=NAME=VALUE]...");
        bool optimize = true;
        for (int i = 2; i < argc; ++i) {
            const std::string arg = argv[i];
            if (arg == "-O0" || arg == "-O2") optimize = arg == "-O2";
            else if (arg.rfind("--llvos-arg=", 0) == 0 && arg.size() > 12 && arg.find('\n') == arg.npos) {
                if (!args.empty()) args += '\n';
                args += arg.substr(12);
            } else throw std::runtime_error("invalid launch argument: " + arg);
        }
        std::ifstream in(argv[1], std::ios::binary);
        if (!in) throw std::runtime_error("cannot open Image");
        image.assign(std::istreambuf_iterator<char>(in), {});
        if (image.find('\0') != image.npos) throw std::runtime_error("invalid Image");
        auto init = runtime_initialize_llvos_LLVOS_LLO1_Execute(1);
        lean_io_mark_end_initialization();
        bool ok = lean_io_result_is_ok(init);
        lean_dec_ref(init);
        if (!ok) throw std::runtime_error("Lean initialization failed");
        auto res = llvos_llo1_prepare(lean_mk_string(image.c_str()), ranks, rank, lean_mk_string(args.c_str()));
        if (!lean_obj_tag(res)) {
            std::string message(lean_string_cstr(lean_ctor_get(res, 0)));
            lean_dec_ref(res);
            throw std::runtime_error(message);
        }
        auto pair = lean_ctor_get(res, 0);
        std::string ir(lean_string_cstr(lean_ctor_get(pair, 0)));
        auto config = lean_ctor_get(pair, 1);
        size_t count = lean_unbox(lean_ctor_get(config, 0));
        scalar = lean_unbox(lean_ctor_get(config, 1));
        lean_dec_ref(res);
        configure(count, map);
        entry = jit.compile(ir, optimize);
    } catch (const std::exception &e) { error = e.what(); }
    if (!unanimous(entry != nullptr)) {
        if (!error.empty()) std::fprintf(stderr, "llvos-image rank %d: %s\n", rank, error.c_str());
        return 1;
    }
    if (!same(image) || !same(args) || !same(map ? map : "")) {
        if (!rank) std::fprintf(stderr, "llvos-image: inconsistent inputs across ranks\n");
        return 1;
    }
    Word result = entry(allocate, launch, waitTicket, load, release);
    if (!rank && failure) std::fprintf(stderr, "llvos-image: %s\n", failure);
    if (!rank && !failure && scalar) std::printf("%llu\n", static_cast<unsigned long long>(result));
    return failure ? 2 : 0;
}
} // namespace

int main(int argc, char **argv) {
    MPI_Init(&argc, &argv);
    MPI_Comm_size(MPI_COMM_WORLD, &ranks);
    MPI_Comm_rank(MPI_COMM_WORLD, &rank);
    int status = run(argc, argv);
    MPI_Finalize();
    return status;
}
