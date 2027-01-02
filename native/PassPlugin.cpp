#include "LLO1ABI.h"
#include <llvm/Config/llvm-config.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/Verifier.h>
#include <llvm/Passes/PassBuilder.h>
#include <llvm/Plugins/PassPlugin.h>
#include <llvm/Transforms/InstCombine/InstCombine.h>
#include <llvm/Transforms/Scalar/SimplifyCFG.h>

using namespace llvm;

namespace {

PreservedAnalyses reject(Module &m, const Twine &why) {
    m.getContext().emitError(Twine("LLVOS pass: ") + why);
    return PreservedAnalyses::none();
}

// Only LLVOS lowering adds this marker to the checked computations. The
// entry retains its callback order, wait boundaries and failure handling.
bool isKernel(const Function &f) {
    return !f.isDeclaration() && f.hasInternalLinkage() && f.hasFnAttribute("llvos.compute");
}

struct Kernels : PassInfoMixin<Kernels> {
    PreservedAnalyses run(Module &m, ModuleAnalysisManager &am) {
        const auto *entry = m.getFunction(LLVOS_ENTRY_NAME);
        if (!entry || entry->isDeclaration() || !entry->hasFnAttribute("llvos.lowered") ||
            entry->getFunctionType()->getNumParams() != 3 || !entry->getReturnType()->isIntegerTy(32))
            return reject(m, "llvos-kernels requires specialized rank IR from llvos --emit-llvm "
                             "(expected " LLVOS_ENTRY_NAME ", LLVM " LLVM_VERSION_STRING ")");
        for (auto &f : m) {
            if (!isKernel(f)) continue;
            for (auto &b : f) for (auto &i : b) {
                if (auto *call = dyn_cast<CallBase>(&i)) {
                    auto *target = call->getCalledFunction();
                    if (!target || !(isKernel(*target) || target->isIntrinsic()))
                        return reject(m, "kernel crosses the rank-control boundary");
                }
            }
        }
        auto &fam = am.getResult<FunctionAnalysisManagerModuleProxy>(m).getManager();
        FunctionPassManager passes;
        passes.addPass(InstCombinePass());
        passes.addPass(SimplifyCFGPass());
        for (auto &f : m)
            if (isKernel(f)) passes.run(f, fam);
        if (verifyModule(m, &errs())) return reject(m, "invalid transformed kernels");
        return PreservedAnalyses::none();
    }
};

} // namespace

extern "C" LLVM_ATTRIBUTE_WEAK PassPluginLibraryInfo llvmGetPassPluginInfo() {
    return {LLVM_PLUGIN_API_VERSION, "LLVOS", "1 (LLVM " LLVM_VERSION_STRING ", " LLVOS_ENTRY_NAME ")",
            [](PassBuilder &pb) {
                pb.registerPipelineParsingCallback([](StringRef name, ModulePassManager &pm,
                                                       ArrayRef<PassBuilder::PipelineElement> inner) {
                    if (!inner.empty()) return false;
                    if (name == "llvos-kernels") pm.addPass(Kernels());
                    else return false;
                    return true;
                });
            }};
}
