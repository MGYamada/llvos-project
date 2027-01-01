#include "Detection.hpp"
#include "Program.hpp"
#include "llvos/check.h"
#include <llvm/Config/llvm-config.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/Verifier.h>
#include <llvm/Passes/PassBuilder.h>
#include <llvm/Plugins/PassPlugin.h>
#include <llvm/Transforms/InstCombine/InstCombine.h>
#include <llvm/Transforms/Scalar/SimplifyCFG.h>
#include <dlfcn.h>
#include <filesystem>

using namespace llvm;

namespace {

PreservedAnalyses reject(Module &m, const Twine &why) {
    m.getContext().emitError(Twine("LLVOS pass: ") + why);
    return PreservedAnalyses::none();
}

// Find the checker shipped alongside this plugin. Do not resolve a compiler
// on the caller's PATH, and never run the module being transformed.
std::filesystem::path checker() {
    Dl_info location{};
    if (!dladdr(reinterpret_cast<const void *>(&checker), &location) || !location.dli_fname) return {};
    std::error_code ec;
    auto file = std::filesystem::canonical(location.dli_fname, ec);
    if (ec) return {};
    auto home = file.parent_path();
    if (home.filename() == "llvos" && home.parent_path().filename() == "lib")
        home = home.parent_path().parent_path();
    return home / "bin" / "llvos";
}

struct SavePolicy : PassInfoMixin<SavePolicy> {
    PreservedAnalyses run(Module &m, ModuleAnalysisManager &) {
        auto *global = m.getNamedGlobal(llvos::programName);
        auto *data = global && global->hasInitializer()
            ? dyn_cast<ConstantDataArray>(global->getInitializer()) : nullptr;
        if (!data || !data->isString() || global->getSection() != llvos::programSection)
            return reject(m, "llvos-jit-o2 requires a distributed module from llvos-as");
        std::string ir;
        raw_string_ostream stream(ir);
        m.print(stream, nullptr);
        auto *result = llvos_check_buffer(checker().c_str(), ir.data(), ir.size(), 0, nullptr);
        if (!result) return reject(m, "could not start the matching SDK checker");
        const int status = llvos_check_exit_code(result);
        if (status) m.getContext().emitError(Twine("LLVOS pass: ") + llvos_check_json(result));
        llvos_check_dispose(result);
        if (status) return PreservedAnalyses::none();

        // Admission has checked the entire carrier. Change only its policy
        // byte, preserving the type and the llvm.used reference.
        auto bytes = data->getAsString().str();
        constexpr std::string_view prefix = LLVOS_IMAGE_PREFIX;
        if (bytes.size() <= prefix.size() + 1 || bytes.compare(0, prefix.size(), prefix) ||
            bytes[prefix.size() + 1] != '|')
            return reject(m, "unsupported LLVOS carrier version");
        bytes[prefix.size()] = llvos::spec(llvos::Policy::O2).tag;
        global->setInitializer(ConstantDataArray::getString(m.getContext(), bytes, false));
        if (verifyModule(m, &errs())) return reject(m, "invalid transformed carrier");
        return PreservedAnalyses::none();
    }
};

bool isKernel(const Function &f) {
    if (f.isDeclaration() || !f.hasInternalLinkage()) return false;
    for (auto prefix : {"worker", "range", "stencil", "edge", "slice"}) {
        auto name = f.getName();
        if (name.consume_front(prefix) && !name.empty() &&
            name.find_first_not_of("0123456789") == StringRef::npos) return true;
    }
    return false;
}

struct Kernels : PassInfoMixin<Kernels> {
    PreservedAnalyses run(Module &m, ModuleAnalysisManager &am) {
        const auto *stamp = m.getNamedMetadata("llvos.rank");
        const auto *entry = m.getFunction(LLVOS_ENTRY_NAME);
        if (!entry || entry->isDeclaration() || !stamp || stamp->getNumOperands() != 1 ||
            m.getNamedGlobal(llvos::programName))
            return reject(m, "llvos-kernels requires specialized rank IR from llvos --emit-llvm");
        auto *node = stamp->getOperand(0);
        auto matches = [&](unsigned i, StringRef value) {
            auto *s = dyn_cast_or_null<MDString>(node->getOperand(i));
            return s && s->getString() == value;
        };
        if (node->getNumOperands() != 2 || !matches(0, std::to_string(llvos::adapterVersion)) || !matches(1, LLVM_VERSION_STRING))
            return reject(m, "expected rank ABI " LLVOS_RANK_ABI_TEXT " and LLVM " LLVM_VERSION_STRING);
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
    return {LLVM_PLUGIN_API_VERSION, "LLVOS", "1 (LLVM " LLVM_VERSION_STRING ", rank ABI " LLVOS_RANK_ABI_TEXT ")",
            [](PassBuilder &pb) {
                pb.registerPipelineParsingCallback([](StringRef name, ModulePassManager &pm,
                                                       ArrayRef<PassBuilder::PipelineElement> inner) {
                    if (!inner.empty()) return false;
                    if (name == "llvos-kernels") pm.addPass(Kernels());
                    else if (name == "llvos-jit-o2") pm.addPass(SavePolicy());
                    else return false;
                    return true;
                });
            }};
}
