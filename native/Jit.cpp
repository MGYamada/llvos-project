#include "Jit.hpp"
#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/IRReader.h>
#include <llvm-c/Target.h>
#include <llvm-c/Transforms/PassBuilder.h>
#include <string_view>
#include <cstdio>
#include <cstdlib>

namespace llvos {

static std::string describe(LLVMErrorRef error) {
    char *message = LLVMGetErrorMessage(error);
    std::string text(message);
    LLVMDisposeErrorMessage(message);
    return text;
}

static void check(LLVMErrorRef error) {
    if (error) throw std::runtime_error(describe(error));
}

// Only the generated kernels may be optimized. In particular do not run
// a whole-module O2 pipeline over the MPI callbacks or control graph.
static bool kernel(LLVMValueRef f, bool o2) {
    const std::string_view name(LLVMGetValueName(f));
    return name.find("range") == 0 || name.find("stencil") == 0 ||
           (o2 && (name.find("worker") == 0 || name.find("edge") == 0));
}

static void optimize(LLVMModuleRef module, bool o2) {
    bool found = false;
    for (auto f = LLVMGetFirstFunction(module); f; f = LLVMGetNextFunction(f)) {
        if (kernel(f, o2)) { found = true; break; }
    }
    if (!found) return;

    LLVMTargetRef target;
    const auto triple = LLVMGetTarget(module);
    char *error = nullptr;
    if (LLVMGetTargetFromTriple(triple, &target, &error)) {
        const std::string reason(error);
        LLVMDisposeMessage(error);
        throw std::runtime_error(reason);
    }
    auto cpu = LLVMGetHostCPUName();
    auto features = LLVMGetHostCPUFeatures();
    auto machine = LLVMCreateTargetMachine(target, triple, cpu, features,
        LLVMCodeGenLevelDefault, LLVMRelocDefault, LLVMCodeModelJITDefault);
    LLVMDisposeMessage(cpu);
    LLVMDisposeMessage(features);
    if (!machine) throw std::runtime_error("cannot create range optimization target");
    auto options = LLVMCreatePassBuilderOptions();
    auto failure = LLVMRunPasses(module, "always-inline", machine, options);
    const char *pipeline = o2 ?
        "function-simplification<O2>,loop-simplify,loop-vectorize,slp-vectorizer,"
        "instcombine<no-verify-fixpoint>,simplifycfg" :
        "instcombine<no-verify-fixpoint>,simplifycfg,loop-simplify,loop-vectorize,"
        "instcombine<no-verify-fixpoint>,simplifycfg";
    // Inlining can remove internal workers. Enumerate live functions afterwards.
    for (auto f = LLVMGetFirstFunction(module); f && !failure; f = LLVMGetNextFunction(f)) {
        if (kernel(f, o2)) failure = LLVMRunPassesOnFunction(f, pipeline, machine, options);
    }
    LLVMDisposePassBuilderOptions(options);
    LLVMDisposeTargetMachine(machine);
    check(failure);
}

Jit::~Jit() { dispose(); }

bool Jit::dispose() {
    if (!engine) return true;
    auto handle = engine;
    engine = nullptr;
    if (auto error = LLVMOrcDisposeLLJIT(handle)) {
        std::fprintf(stderr, "LLVOS ORC shutdown: %s\n", describe(error).c_str());
        return false;
    }
    return true;
}

static void dump(LLVMModuleRef module, int rank, const char *phase) {
    const char *dir = std::getenv("LLVOS_JIT_DUMP");
    if (!dir || !*dir) return;
    auto path = std::string(dir) + "/rank-" + std::to_string(rank) + "." + phase + ".ll";
    char *error = nullptr;
    if (LLVMPrintModuleToFile(module, path.c_str(), &error)) {
        const std::string reason(error);
        LLVMDisposeMessage(error);
        throw std::runtime_error("cannot write " + path + ": " + reason);
    }
}

Entry Jit::prepare(const std::string &ir, bool o2, int rank) {
    if (LLVMInitializeNativeTarget() || LLVMInitializeNativeAsmPrinter())
        throw std::runtime_error("failed to initialize the native LLVM target");
    check(LLVMOrcCreateLLJIT(&engine, nullptr));

    auto context = LLVMContextCreate();
    auto buffer = LLVMCreateMemoryBufferWithMemoryRange(ir.c_str(), ir.size(), "llvos", 1);
    char *message = nullptr;
    LLVMModuleRef module = nullptr;
    const auto failed = LLVMParseIRInContext2(context, buffer, &module, &message);
    LLVMDisposeMemoryBuffer(buffer);
    if (!failed) {
        LLVMSetTarget(module, LLVMOrcLLJITGetTripleString(engine));
        LLVMSetDataLayout(module, LLVMOrcLLJITGetDataLayoutStr(engine));
    }
    if (failed || LLVMVerifyModule(module, LLVMReturnStatusAction, &message)) {
        const std::string reason = message ? message : "invalid LLVM module";
        LLVMDisposeMessage(message);
        if (module) LLVMDisposeModule(module);
        LLVMContextDispose(context);
        throw std::runtime_error(reason);
    }
    LLVMDisposeMessage(message);
    try {
        dump(module, rank, "before");
        optimize(module, o2);
        message = nullptr;
        if (LLVMVerifyModule(module, LLVMReturnStatusAction, &message)) {
            const std::string reason(message);
            LLVMDisposeMessage(message);
            throw std::runtime_error("invalid optimized module: " + reason);
        }
        LLVMDisposeMessage(message);
        dump(module, rank, "after");
    } catch (...) {
        LLVMDisposeModule(module);
        LLVMContextDispose(context);
        throw;
    }
    auto safe = LLVMOrcCreateNewThreadSafeContextFromLLVMContext(context);
    auto owned = LLVMOrcCreateNewThreadSafeModule(module, safe);
    LLVMOrcDisposeThreadSafeContext(safe);
    check(LLVMOrcLLJITAddLLVMIRModule(engine, LLVMOrcLLJITGetMainJITDylib(engine), owned));
    LLVMOrcExecutorAddress address;
    check(LLVMOrcLLJITLookup(engine, &address, "llvos_entry"));
    return reinterpret_cast<Entry>(address);
}

} // namespace llvos
