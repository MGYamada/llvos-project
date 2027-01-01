// CPU runner for checked LLO 1 Images. Only regenerated LLVM receives the
// runtime callback table. Verification is mandatory at both optimization levels.
#include "LLO1Runtime.hpp"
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
lean_object *llvos_llo1_prepare(lean_object *, uint32_t, uint32_t, lean_object *);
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


struct Options {
    std::string image, arguments;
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
        if (argc < first)
            throw std::runtime_error("usage: llvos-image IMAGE [-O0|-O2] [--llvos-arg=NAME=VALUE]...");
        bool hasLimit = false;
        for (int i = first; i < argc; ++i) {
            const std::string arg = argv[i];
            if (arg == "-O0" || arg == "-O2") optimize = arg == "-O2";
            else if (arg.rfind("--llvos-arg=", 0) == 0) add(arg.substr(12));
            else if (arg.rfind("--llvos-part=", 0) == 0) parts.push_back(arg.substr(13));
            else if (arg == "--dump-arrays") dump = true;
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
        auto init = runtime_initialize_llvos_LLVOS_LLO1_Execute(1);
        lean_io_mark_end_initialization();
        bool ok = lean_io_result_is_ok(init);
        lean_dec_ref(init);
        return ok;
    }();
    if (!ready) throw std::runtime_error("Lean initialization failed");
}

void show(const Runtime &rt, bool dump) {
    if (dump) {
        for (const auto &p : rt.params) {
            if (p.access != LLVOS_ACCESS_MUT) continue;
            std::printf("%s=[", p.name.c_str());
            const size_t w = width(p.type);
            for (size_t off = 0; off < p.assembled.size(); off += w) {
                auto s = format(p.type, read(p.assembled.data()+off, w));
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
    std::string layout, settings;
    try {
        if (!error.empty()) throw std::runtime_error(error);
        if (opts.image.find('\0') != opts.image.npos) throw std::runtime_error("invalid Image");
        initialize();
        auto res = llvos_llo1_prepare(lean_mk_string(opts.image.c_str()), rt.ranks, rt.rank,
                                      lean_mk_string(opts.arguments.c_str()));
        if (!lean_obj_tag(res)) {
            std::string message(lean_string_cstr(lean_ctor_get(res, 0)));
            lean_dec_ref(res);
            throw std::runtime_error(message);
        }
        auto pair = lean_ctor_get(res, 0);
        std::string ir(lean_string_cstr(lean_ctor_get(pair, 0)));
        layout.assign(lean_string_cstr(lean_ctor_get(pair, 1)));
        lean_dec_ref(res);
        rt.limit = opts.limit;
        rt.configure(layout, opts.placement);
        if (call) rt.bind(*call);
        for (const auto &part : opts.parts) rt.addPart(part);
        settings = std::to_string(opts.limit) + (opts.optimize ? " O2 " : " O0 ") +
                   (opts.placement ? opts.placement : "");
        entry = jit.compile(ir, opts.optimize);
    } catch (const std::exception &e) { error = e.what(); }
    if (!rt.unanimous(entry != nullptr)) {
        if (error.empty()) error = "launch preparation failed on another rank";
        return 1;
    }
    if (!rt.same(opts.image) || !rt.same(layout) || !rt.same(settings)) {
        error = "inconsistent inputs across ranks";
        return 1;
    }
    if (!rt.importArrays()) {
        error = rt.message();
        return 1;
    }
    int status = rt.execute(entry);
    if (call && !status) {
        for (size_t i = 0; i < rt.results.size(); ++i)
            call->results[i] = {rt.resultTypes[i], rt.results[i]};
    }
    if (!call && !rt.rank) show(rt, opts.dump);
    error = rt.message();
    return status;
}

} // namespace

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

extern "C" int llvos_image_main(int argc, char **argv, const char *image, size_t length) {
    MPI_Init(&argc, &argv);
    Runtime rt(MPI_COMM_WORLD);
    Options opts;
    std::string error;
    try { opts.parse(argc, argv, image, length); }
    catch (const std::exception &e) { error = e.what(); }
    int status = run(rt, opts, nullptr, error);
    if (status == 1)
        std::fprintf(stderr, "llvos-image rank %d: %s\n", rt.rank, error.c_str());
    else if (status && !rt.rank)
        std::fprintf(stderr, "llvos-image: %s\n", error.c_str());
    MPI_Finalize();
    return status;
}

} // namespace llvos::cpu
