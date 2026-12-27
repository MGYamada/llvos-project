#include "Jit.hpp"
#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/IRReader.h>
#include <llvm-c/Target.h>
#include <llvm-c/Transforms/PassBuilder.h>
#include <string_view>
#include <cstdio>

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

// Keep the optimization pipeline off the orchestration code. Only span
// loops need worker inlining and target-specific vectorization.
static void optimizeRanges(LLVMModuleRef module) {
    std::vector<LLVMValueRef> loops;
    for (auto f = LLVMGetFirstFunction(module); f; f = LLVMGetNextFunction(f)) {
        const std::string_view name(LLVMGetValueName(f));
        if (name.find("range") == 0 || name.find("stencil") == 0) loops.push_back(f);
    }
    if (loops.empty()) return;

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
    for (auto loop : loops) {
        if (failure) break;
        failure = LLVMRunPassesOnFunction(loop,
            "instcombine<no-verify-fixpoint>,simplifycfg,loop-simplify,loop-vectorize,"
            "instcombine<no-verify-fixpoint>,simplifycfg",
            machine, options);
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

Entry Jit::prepare(const std::string &ir) {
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
        optimizeRanges(module);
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
