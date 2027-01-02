// CPU runner for checked LLO 1 Images. Only regenerated LLVM receives the
// runtime callback table. Verification is mandatory at both optimization levels.
#include "LLO1Runtime.hpp"
#include "LLO1Trace.hpp"
#include "ObjectCache.hpp"
#include <lean/lean.h>
#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/IRReader.h>
#include <llvm-c/LLJIT.h>
#include <llvm-c/Target.h>
#include <llvm-c/Transforms/PassBuilder.h>
#include <charconv>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <stdexcept>

extern "C" {
lean_object *runtime_initialize_llvos_LLVOS_LLO1_Execute(uint8_t);
lean_object *llvos_llo1_source(lean_object *, lean_object *, lean_object *);
lean_object *llvos_llo1_prepare(lean_object *, uint32_t, uint32_t, uint32_t, uint32_t, lean_object *);
}

namespace llvos::cpu {
namespace {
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

using Module = std::unique_ptr<LLVMOpaqueModule, decltype(&LLVMDisposeModule)>;

Module parseModule(LLVMContextRef ctx, const std::string &ir) {
    auto buf = LLVMCreateMemoryBufferWithMemoryRange(ir.c_str(), ir.size(), "LLO1", 1);
    char *why = nullptr;
    LLVMModuleRef raw = nullptr;
    bool failed = LLVMParseIRInContext2(ctx, buf, &raw, &why);
    LLVMDisposeMemoryBuffer(buf);
    if (failed) {
        std::string message(why);
        LLVMDisposeMessage(why);
        throw std::runtime_error(message);
    }
    return Module(raw, LLVMDisposeModule);
}

struct Jit {
    ObjectCache cache;
    LLVMOrcLLJITRef engine = nullptr;
    ~Jit() {
        if (engine)
            if (auto err = LLVMOrcDisposeLLJIT(engine)) LLVMConsumeError(err);
    }

    Entry compile(const std::string &ir, const std::string &logicalIR, const Runtime &rt, bool optimize) {
        if (LLVMInitializeNativeTarget() || LLVMInitializeNativeAsmPrinter())
            throw std::runtime_error("cannot initialize LLVM target");
        check(LLVMOrcCreateLLJIT(&engine, nullptr));
        std::unique_ptr<LLVMOpaqueContext, decltype(&LLVMContextDispose)>
            ctx(LLVMContextCreate(), LLVMContextDispose);
        // All routes, including direct MPI input and cache hits, must also
        // produce a valid LLVM module before LLVOS specialization.
        verify(parseModule(ctx.get(), logicalIR).get());
        auto mod = parseModule(ctx.get(), ir);
        auto raw = mod.get();
        LLVMSetTarget(raw, LLVMOrcLLJITGetTripleString(engine));
        LLVMSetDataLayout(raw, LLVMOrcLLJITGetDataLayoutStr(engine));
        verify(raw);
        auto lookup = Clock::now();
        const bool hit = cache.lookup(engine, ir, {LLVOS_ENTRY_NAME, optimize ? "O2" : "O0",
                                                    logicalIR, rt.ranks, rt.rank, "cpu"});
        double lookupMs = elapsed(lookup);
        auto codegen = Clock::now();
        if (!hit && optimize) {
            auto options = LLVMCreatePassBuilderOptions();
            auto err = LLVMRunPasses(raw, "default<O2>", nullptr, options);
            LLVMDisposePassBuilderOptions(options);
            check(err);
            verify(raw);
        }
        if (hit) cache.load(engine);
        else {
            auto safe = LLVMOrcCreateNewThreadSafeContextFromLLVMContext(ctx.release());
            auto owned = LLVMOrcCreateNewThreadSafeModule(mod.release(), safe);
            LLVMOrcDisposeThreadSafeContext(safe);
            check(LLVMOrcLLJITAddLLVMIRModule(engine, LLVMOrcLLJITGetMainJITDylib(engine), owned));
        }
        LLVMOrcExecutorAddress address = 0;
        check(LLVMOrcLLJITLookup(engine, &address, LLVOS_ENTRY_NAME));
        double codegenMs = elapsed(codegen);
        auto save = Clock::now();
        if (!hit) cache.commit(rt.rank);
        double storeMs = elapsed(save);
        if (auto report = std::getenv("LLVOS_TIMING"); report && std::string_view(report) == "1")
            std::fprintf(stderr, "LLVOS cache rank=%d status=%s lookup_ms=%.3f %s_ms=%.3f store_ms=%.3f\n",
                         rt.rank, cache.status(), lookupMs, hit ? "load" : "compile", codegenMs, storeMs);
        return reinterpret_cast<Entry>(address);
    }
};

struct Options {
    std::string image, arguments, trace;
    bool replay = false;
    std::vector<std::string> parts;
    const char *placement = nullptr;
    bool optimize = true, dump = false;
    Word limit = LLVOS_DEFAULT_LIMIT;

    void add(const std::string &arg) {
        if (arg.empty() || arg.find('\n') != arg.npos) throw std::runtime_error("invalid argument");
        if (!arguments.empty()) arguments += '\n';
        arguments += arg;
    }

    void parse(int argc, char **argv, const char *embedded, size_t length) {
        placement = std::getenv("LLVOS_PLACEMENT");
        const int first = embedded ? 1 : 2;
        if (!embedded && argc > 1 && std::string_view(argv[1]) == "--llvos-arg")
            throw std::runtime_error(argumentHint);
        if (argc < first)
            throw std::runtime_error("usage: llvos-image IMAGE [-O0|-O2] [--llvos-arg=NAME=VALUE]...");
        bool hasLimit = false;
        for (int i = first; i < argc; ++i) {
            const std::string arg = argv[i];
            if (arg == "-O0" || arg == "-O2") optimize = arg == "-O2";
            else if (arg == "--llvos-arg") throw std::runtime_error(argumentHint);
            else if (arg.rfind("--llvos-arg=", 0) == 0) add(arg.substr(12));
            else if (arg.rfind("--llvos-part=", 0) == 0) parts.push_back(arg.substr(13));
            else if (arg == "--dump-arrays") dump = true;
            else if (arg.rfind("--trace=", 0) == 0 || arg.rfind("--replay=", 0) == 0) {
                if (!trace.empty()) throw std::runtime_error("specify either --trace or --replay once");
                replay = arg.rfind("--replay=", 0) == 0;
                trace = arg.substr(replay ? 9 : 8);
                if (trace.empty()) throw std::runtime_error("expected a Trace path");
            }
            else if (arg.rfind("--kernel-limit=", 0) == 0) {
                auto end = arg.data()+arg.size();
                auto r = std::from_chars(arg.data()+15, end, limit);
                if (hasLimit || r.ec != std::errc{} || r.ptr != end || !limit || limit > INT64_MAX)
                    throw std::runtime_error("invalid kernel execution limit");
                hasLimit = true;
            } else throw std::runtime_error("invalid launch argument: " + arg);
        }
        if (embedded) image.assign(embedded, length);
        else {
            std::ifstream in(argv[1], std::ios::binary);
            if (!in) throw std::runtime_error("cannot open Image");
            image.assign(std::istreambuf_iterator<char>(in), {});
            if (in.bad()) throw std::runtime_error("cannot read Image");
        }
    }

    void parse(const llvos_call &call) {
        if (!call.image || !call.image_size || (call.argument_count && !call.arguments) ||
            (call.array_count && !call.arrays) || call.kernel_limit > INT64_MAX)
            throw std::runtime_error("invalid launch descriptor");
        image.assign(static_cast<const char *>(call.image), call.image_size);
        if (call.kernel_limit) limit = call.kernel_limit;
        placement = call.placement;
        for (size_t i = 0; i < call.argument_count; ++i) {
            if (!call.arguments[i]) throw std::runtime_error("null argument");
            add(call.arguments[i]);
        }
        for (size_t i = 0; i < call.array_count; ++i) {
            const auto &a = call.arrays[i];
            if (!a.name) throw std::runtime_error("null external array name");
            add(std::string(a.name) + "=" + std::to_string(a.length));
        }
    }
};

void initialize() {
    static bool ready = [] {
        const uint16_t one = 1;
        if (*reinterpret_cast<const Byte *>(&one) != 1)
            throw std::runtime_error("LLO 1 CPU arrays require a little-endian host");
        auto init = runtime_initialize_llvos_LLVOS_LLO1_Execute(1);
        lean_io_mark_end_initialization();
        bool ok = lean_io_result_is_ok(init);
        lean_dec_ref(init);
        return ok;
    }();
    if (!ready) throw std::runtime_error("Lean initialization failed");
}

lean_object *byteArray(const std::string &bytes) {
    auto input = lean_alloc_sarray(1, bytes.size(), bytes.size());
    std::memcpy(lean_sarray_cptr(input), bytes.data(), bytes.size());
    return input;
}

void show(const Runtime &rt, bool dump) {
    if (dump) {
        for (const auto &p : rt.params) {
            if (p.access != LLVOS_ACCESS_MUT) continue;
            std::printf("%s=[", p.name.c_str());
            const size_t w = width(p.type);
            for (size_t off = 0; off < p.display.size(); off += w) {
                auto s = format(p.type, read(p.display.data()+off, w));
                std::printf("%s%s", off ? "," : "", s.c_str());
            }
            std::puts("]");
        }
    }
    if (rt.error) return;
    for (size_t i = 0; i < rt.results.size(); ++i)
        std::printf("%s%s", i ? " " : "", format(rt.resultTypes[i], rt.results[i]).c_str());
    if (!rt.results.empty()) std::putchar('\n');
}

int run(Runtime &rt, Options &opts, const llvos_call *call, std::string &error) {
    Jit jit;
    Entry entry = nullptr;
    std::string layout, settings, logicalIR;
    Trace trace;
    auto start = Clock::now();
    try {
        if (!error.empty()) throw std::runtime_error(error);
        initialize();
        auto res = llvos_llo1_prepare(byteArray(opts.image), rt.ranks, rt.rank,
                                      LLVOS_GENERATION, LLVOS_RUNTIME, lean_mk_string(opts.arguments.c_str()));
        if (!lean_obj_tag(res)) {
            std::string message(lean_string_cstr(lean_ctor_get(res, 0)));
            lean_dec_ref(res);
            throw std::runtime_error(message);
        }
        auto pair = lean_ctor_get(res, 0);
        std::string ir(lean_string_cstr(lean_ctor_get(pair, 0)));
        auto info = lean_ctor_get(pair, 1);
        layout.assign(lean_string_cstr(lean_ctor_get(info, 0)));
        logicalIR.assign(lean_string_cstr(lean_ctor_get(info, 1)));
        lean_dec_ref(res);
        rt.timing.specialize = elapsed(start);
        auto bind = Clock::now();
        rt.limit = opts.limit;
        rt.configure(layout, opts.placement);
        if (call) rt.bind(*call);
        for (const auto &part : opts.parts) rt.addPart(part);
        if (!opts.trace.empty()) trace.open(rt, opts.trace, opts.replay);
        settings = std::to_string(opts.limit) + (opts.optimize ? " O2 " : " O0 ");
        settings += opts.trace.empty() ? "off" : opts.replay ? "replay" : "record";
        for (int rank : rt.placement) settings += "," + std::to_string(rank);
        rt.timing.bind = elapsed(bind);
        auto compile = Clock::now();
        entry = jit.compile(ir, logicalIR, rt, opts.optimize);
        rt.timing.jit = elapsed(compile);
    } catch (const std::exception &e) { error = e.what(); }
    if (!rt.unanimous(entry != nullptr)) {
        if (error.empty()) error = "launch preparation failed on another rank";
        return 1;
    }
    if (!rt.same(opts.image) || !rt.same(layout) || !rt.same(settings)) {
        error = "inconsistent inputs across ranks";
        return 1;
    }
    if (!rt.importArrays(opts.dump)) {
        error = rt.message();
        return 1;
    }
    if (rt.trace) {
        try { trace.begin(rt, logicalIR); }
        catch (const std::exception &e) { error = e.what(); }
        if (!rt.unanimous(error.empty())) {
            if (error.empty()) error = "Trace input mismatch on another rank";
            return 1;
        }
    }
    double admission = elapsed(start);
    auto execute = Clock::now();
    int status = rt.execute(entry);
    if (auto report = std::getenv("LLVOS_TIMING"); report && std::string_view(report) == "1") {
        const auto &t = rt.timing;
        std::fprintf(stderr, "LLVOS timing rank=%d read_ms=%.3f broadcast_ms=%.3f admission_ms=%.3f "
                     "jit_ms=%.3f execute_ms=%.3f\n",
                     rt.rank, t.read, t.broadcast, admission, t.jit, elapsed(execute));
        std::fprintf(stderr, "LLVOS phases rank=%d mpi_init_ms=%.3f bind_ms=%.3f specialize_ms=%.3f\n",
                     rt.rank, t.init, t.bind, t.specialize);
    }
    if (rt.trace) {
        try { trace.finish(rt); }
        catch (const std::exception &e) { error = e.what(); }
        if (!rt.unanimous(error.empty())) {
            if (error.empty()) error = "Trace processing failed on another rank";
            return 1;
        }
    }
    if (call && !status) {
        for (size_t i = 0; i < rt.results.size(); ++i)
            call->results[i] = {rt.resultTypes[i], rt.results[i]};
    }
    if (!call && !rt.rank) show(rt, opts.dump);
    error = rt.message();
    return status;
}

} // namespace

std::string compileSource(Runtime &rt, const std::string &bytes, const std::string &entry, const std::string &library) {
    initialize();
    auto r = llvos_llo1_source(byteArray(bytes), lean_mk_string(entry.c_str()), lean_mk_string(library.c_str()));
    std::unique_ptr<lean_object, decltype(&lean_dec_ref)> owned(r, lean_dec_ref);
    auto value = lean_ctor_get(r, 0);
    if (!lean_obj_tag(r)) throw std::runtime_error(lean_string_cstr(value));
    // File positions belong only to this reader. They never change Image
    // identity, the cross-rank agreement check or replay.
    auto splits = lean_ctor_get(value, 1);
    rt.splitLines.resize(lean_array_size(splits));
    for (size_t i = 0; i < rt.splitLines.size(); ++i) {
        auto lines = lean_array_get_core(splits, i);
        for (size_t j = 0; j < lean_array_size(lines); ++j)
            rt.splitLines[i].push_back(lean_unbox(lean_array_get_core(lines, j)));
    }
    return lean_string_cstr(lean_ctor_get(value, 0));
}

extern "C" int llvos_run_image(MPI_Comm comm, const llvos_call *call, char *error, size_t capacity) {
    Runtime rt(comm);
    Options opts;
    std::string message;
    try {
        if (!call) throw std::runtime_error("null launch descriptor");
        opts.parse(*call);
    } catch (const std::exception &e) { message = e.what(); }
    int status = run(rt, opts, call, message);
    if (error && capacity) std::snprintf(error, capacity, "%s", message.c_str());
    return status;
}

int runImage(Runtime &rt, int argc, char **argv, const char *image, size_t length, const char *tool) {
    Options opts;
    std::string error;
    auto start = Clock::now();
    try { opts.parse(argc, argv, image, length); }
    catch (const std::exception &e) { error = e.what(); }
    rt.timing.read += elapsed(start);
    int status = run(rt, opts, nullptr, error);
    if (status == 1)
        std::fprintf(stderr, "%s rank %d: %s\n", tool, rt.rank, error.c_str());
    else if (status && !rt.rank)
        std::fprintf(stderr, "%s: %s\n", tool, error.c_str());
    return status;
}

extern "C" int LLVOS_IMAGE_MAIN(int argc, char **argv, const char *image, size_t length) {
    auto start = Clock::now();
    MPI_Init(&argc, &argv);
    Runtime rt(MPI_COMM_WORLD);
    rt.timing.init = elapsed(start);
    int status = 1;
    if (rt.same("image")) status = runImage(rt, argc, argv, image, length, "llvos-image");
    else if (!rt.rank) std::fputs("llvos-image: inconsistent input modes across ranks\n", stderr);
    MPI_Finalize();
    return status;
}

} // namespace llvos::cpu
