#include "Jit.hpp"
#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/IRReader.h>
#include <llvm-c/Target.h>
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
    auto safe = LLVMOrcCreateNewThreadSafeContextFromLLVMContext(context);
    auto owned = LLVMOrcCreateNewThreadSafeModule(module, safe);
    LLVMOrcDisposeThreadSafeContext(safe);
    check(LLVMOrcLLJITAddLLVMIRModule(engine, LLVMOrcLLJITGetMainJITDylib(engine), owned));
    LLVMOrcExecutorAddress address;
    check(LLVMOrcLLJITLookup(engine, &address, "llvos_entry"));
    return reinterpret_cast<Entry>(address);
}

} // namespace llvos
