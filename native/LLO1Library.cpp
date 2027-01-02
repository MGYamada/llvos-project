#include "LLO1Library.hpp"
#include <llvm/Bitcode/BitcodeReader.h>
#include <llvm/IR/DiagnosticInfo.h>
#include <llvm/IR/DiagnosticPrinter.h>
#include <llvm/IR/Dominators.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/Intrinsics.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/Verifier.h>
#include <llvm/IRReader/IRReader.h>
#include <llvm/Linker/Linker.h>
#include <llvm/Support/MemoryBuffer.h>
#include <llvm/Support/SourceMgr.h>
#include <llvm/Support/raw_ostream.h>
#include <llvm/Transforms/Utils/ModuleUtils.h>
#include <llvm/Transforms/Utils/PromoteMemToReg.h>
#include <algorithm>
#include <iterator>
#include <map>
#include <stdexcept>

namespace llvos::cpu {
namespace {

void verify(const llvm::Module &m) {
    std::string text;
    llvm::raw_string_ostream out(text);
    if (llvm::verifyModule(m, &out)) throw std::runtime_error(text);
}

bool reserved(llvm::StringRef name) {
    return name.starts_with("llvos.") || name.starts_with("llvos_") || name.starts_with("__llvos");
}

// LLVM verifies the overload. Lean checks the precise LLO signature and
// immediate operands again, including when loading a saved Image.
bool supportedIntrinsic(const llvm::Function &f) {
    static const llvm::StringRef names[] = {
#include "LLO1Intrinsics.inc"
    };
    auto id = f.getIntrinsicID();
    if (!id || !f.isDeclaration()) return false;
    auto base = llvm::Intrinsic::getBaseName(id);
    if (std::find(std::begin(names), std::end(names), base) == std::end(names)) return false;
    auto scalar = [](llvm::Type *t) {
        return t->isFloatTy() || t->isDoubleTy() || (t->isIntegerTy() && t->getIntegerBitWidth() <= 64);
    };
    for (const auto &arg : f.args())
        if (!scalar(arg.getType()) && !arg.getType()->isMetadataTy()) return false;
    if (auto *pair = llvm::dyn_cast<llvm::StructType>(f.getReturnType()))
        return pair->getNumElements() == 2 && scalar(pair->getElementType(0)) && scalar(pair->getElementType(1));
    return scalar(f.getReturnType());
}

void rejectDistributed(const llvm::AttributeList &attrs) {
    for (auto index : attrs.indexes())
        for (auto attr : attrs.getAttributes(index))
            if (attr.isStringAttribute() && reserved(attr.getKindAsString()))
                throw std::runtime_error("expected an ordinary calculation library, found a reserved LLVOS attribute");
}

// A helper is rechecked as scalar SSA, then compiled for the launch
// target. Never forward a source CPU, optimizer promise or call ABI.
bool importable(llvm::Attribute a) {
    if (a.isStringAttribute()) {
        auto k = a.getKindAsString(), v = a.getValueAsString();
        if (k == "min-legal-vector-width" || k == "stack-protector-buffer-size")
            return !v.empty() && v.find_first_not_of("0123456789") == llvm::StringRef::npos;
        return k == "target-cpu" || k == "target-features" || k == "tune-cpu" ||
               k == "frame-pointer" || (k == "no-trapping-math" && v == "true");
    }
    using A = llvm::Attribute;
    switch (a.getKindAsEnum()) {
    case A::NoUndef: case A::Range:
    case A::NoFree: case A::NoSync: case A::NoRecurse: case A::NoUnwind:
    case A::MustProgress: case A::WillReturn: case A::Memory:
    case A::AlwaysInline: case A::NoInline: case A::OptimizeNone:
    case A::StackProtect: case A::StackProtectReq: case A::StackProtectStrong: case A::UWTable:
        return true;
    default:
        return false;
    }
}

void checkAttributes(llvm::AttributeList attrs, const std::string &label) {
    rejectDistributed(attrs);
    for (auto index : attrs.indexes())
        for (auto attr : attrs.getAttributes(index))
            if (!importable(attr))
                throw std::runtime_error("unsupported attribute " + attr.getAsString() + " in " + label);
}

struct Interfaces {
    std::string triple, layout;
    struct Symbol {
        llvm::Type *type;
        std::string first, strong;
    };
    std::map<std::string, Symbol> symbols;

    static void property(std::string &old, const std::string &value, const char *kind) {
        if (value.empty()) return;
        if (!old.empty() && old != value) throw std::runtime_error(std::string(kind) + " mismatch");
        old = value;
    }

    void symbol(const llvm::GlobalValue &g, const std::string &path) {
        if (g.hasLocalLinkage()) return;
        auto name = g.getName().str();
        auto [it, fresh] = symbols.try_emplace(name, Symbol{g.getValueType(), path, {}});
        auto &s = it->second;
        if (!fresh && s.type != g.getValueType()) {
            auto *a = llvm::dyn_cast<llvm::StructType>(s.type);
            auto *b = llvm::dyn_cast<llvm::StructType>(g.getValueType());
            if (!a || !b || !a->isLayoutIdentical(b))
                throw std::runtime_error("type mismatch for @" + name + " (also in " + s.first + ")");
        }
        if (g.isDeclarationForLinker() || g.isWeakForLinker()) return;
        if (!s.strong.empty())
            throw std::runtime_error("duplicate definition @" + name + " (also in " + s.strong + ")");
        s.strong = path;
    }

    void add(llvm::Module &m, const std::string &path) {
        property(triple, m.getTargetTriple().str(), "target triple");
        property(layout, m.getDataLayoutStr(), "data layout");
        if (!m.alias_empty() || !m.ifunc_empty() || !m.getModuleInlineAsm().empty())
            throw std::runtime_error("expected only ordinary calculation functions in LLVM library");
        // LLVM may link unused data declarations from C/C++ translation
        // units. No load, initializer dependency or constructor may use it.
        for (auto &g : m.globals()) {
            if (!g.use_empty() || reserved(g.getName()) || g.getName().starts_with("llvm.") ||
                g.getName().starts_with("llo.private."))
                throw std::runtime_error("unsupported global data @" + g.getName().str());
            symbol(g, path);
        }
        for (const auto &md : m.named_metadata())
            if (reserved(md.getName())) throw std::runtime_error("reserved LLVOS metadata");
        for (auto &f : m) {
            auto name = f.getName();
            auto label = "@" + name.str();
            if (reserved(name) || name.starts_with("llo.private."))
                throw std::runtime_error("expected an ordinary function, found reserved symbol " + label);
            rejectDistributed(f.getAttributes());
            if (name.starts_with("llvm.")) {
                if (!supportedIntrinsic(f))
                    throw std::runtime_error("unsupported intrinsic " + label);
                continue;
            }
            if ((!f.hasExternalLinkage() && !f.hasLocalLinkage() && !f.hasLinkOnceLinkage() &&
                 !f.hasWeakLinkage() && !f.hasAvailableExternallyLinkage()) ||
                f.getAddressSpace() || f.isVarArg() || f.getCallingConv() != llvm::CallingConv::C)
                throw std::runtime_error("unsupported linkage or calling convention for " + label);
            checkAttributes(f.getAttributes(), label);
            symbol(f, path);
            for (auto &block : f)
                for (auto &inst : block)
                    if (auto *call = llvm::dyn_cast<llvm::CallBase>(&inst)) {
                        checkAttributes(call->getAttributes(), label);
                        auto *callee = call->getCalledFunction();
                        if (!callee || call->getCallingConv() != llvm::CallingConv::C ||
                            call->getFunctionType() != callee->getFunctionType())
                            throw std::runtime_error("unsupported call in " + label);
                    }
        }
    }
};

std::unique_ptr<llvm::Module> read(llvm::LLVMContext &ctx, llvm::StringRef path) {
    if (!path.ends_with(".ll") && !path.ends_with(".bc"))
        throw std::runtime_error("expected a .ll or .bc calculation library");
    auto file = llvm::MemoryBuffer::getFile(path);
    if (!file) throw std::runtime_error("cannot read library: " + file.getError().message());
    auto *data = reinterpret_cast<const unsigned char *>((*file)->getBufferStart());
    if (llvm::isBitcode(data, data + (*file)->getBufferSize()) != path.ends_with(".bc"))
        throw std::runtime_error("expected LLVM input matching the .ll or .bc extension");
    llvm::SMDiagnostic diag;
    auto m = llvm::parseIR((*file)->getMemBufferRef(), diag, ctx);
    if (!m) throw std::runtime_error("LLVM parse error: " + diag.getMessage().str());
    verify(*m);
    return m;
}

void scalarSSA(llvm::Function &f) {
    // Bring Clang's unoptimized, non-escaping scalar locals into SSA.
    // Leave all other memory operations for the scalar checker to reject.
    llvm::SmallVector<llvm::AllocaInst *> locals;
    for (auto &inst : f.getEntryBlock()) {
        auto *a = llvm::dyn_cast<llvm::AllocaInst>(&inst);
        if (!a || a->isArrayAllocation() || !llvm::isAllocaPromotable(a)) continue;
        auto *type = a->getAllocatedType();
        if (type->isIntegerTy() || type->isFloatTy() || type->isDoubleTy()) locals.push_back(a);
    }
    if (!locals.empty()) {
        llvm::DominatorTree tree(f);
        llvm::PromoteMemToReg(locals, tree);
    }
    f.setAttributes({});
    f.setComdat(nullptr);
    f.setLinkage(llvm::GlobalValue::ExternalLinkage);
    f.setDSOLocal(false);
    f.setUnnamedAddr(llvm::GlobalValue::UnnamedAddr::None);
    for (auto &block : f)
        for (auto &inst : block) {
            if (auto *call = llvm::dyn_cast<llvm::CallInst>(&inst)) {
                call->setAttributes({});
                if (call->getTailCallKind() == llvm::CallInst::TCK_Tail)
                    call->setTailCallKind(llvm::CallInst::TCK_None);
            }
            if (inst.isTerminator()) inst.setMetadata(llvm::LLVMContext::MD_loop, nullptr);
        }
}

} // namespace

std::string linkLibraries(const std::vector<std::string> &paths) {
    if (paths.empty()) return {};
    std::string why;
    llvm::LLVMContext context;
    context.setDiagnosticHandlerCallBack([](const llvm::DiagnosticInfo *diag, void *p) {
        llvm::raw_string_ostream out(*static_cast<std::string *>(p));
        llvm::DiagnosticPrinterRawOStream printer(out);
        diag->print(printer);
    }, &why);
    Interfaces abi;
    std::vector<std::unique_ptr<llvm::Module>> inputs;
    for (const auto &path : paths) {
        try {
            inputs.push_back(read(context, path));
            abi.add(*inputs.back(), path);
        } catch (const std::exception &e) {
            throw std::runtime_error(path + ": " + e.what());
        }
    }
    auto &linked = *inputs.front();
    for (auto &input : inputs) {
        if (!abi.triple.empty()) input->setTargetTriple(llvm::Triple(abi.triple));
        if (!abi.layout.empty()) input->setDataLayout(abi.layout);
        // LLVM cannot see calls from .llo. Keep discardable definitions
        // alive through linking even when they occur in a later module.
        // Only functions are exported to Lean, never this retention list.
        llvm::SmallVector<llvm::GlobalValue *> visible;
        for (auto &f : *input)
            if (f.hasLinkOnceLinkage()) visible.push_back(&f);
        if (!visible.empty()) llvm::appendToCompilerUsed(*input, visible);
    }
    for (size_t i = 1; i < inputs.size(); ++i)
        if (llvm::Linker::linkModules(linked, std::move(inputs[i])))
            throw std::runtime_error("LLVM link failed: " + why);
    verify(linked);
    std::string text;
    llvm::raw_string_ostream out(text);
    for (auto &f : linked) {
        if (f.isDeclarationForLinker()) continue;
        if (f.hasLocalLinkage()) {
            // A private helper is available through the module's own calls
            // only. Its imported name is outside the source namespace.
            f.setName("llo.private." + f.getName());
        }
        scalarSSA(f);
    }
    verify(linked);
    for (auto &f : linked) {
        if (f.isDeclarationForLinker()) continue;
        // Stabilize implicit LLVM slot numbers, including the entry label of
        // a loop. The importer treats all blocks as explicitly named.
        for (auto &p : f.args()) if (!p.hasName()) p.setName("arg");
        for (auto &block : f) {
            if (!block.hasName()) block.setName("block");
            for (auto &inst : block)
                if (!inst.getType()->isVoidTy() && (!inst.hasName() || inst.getName().starts_with(".")))
                    inst.setName("value");
        }
        f.print(out);
        out << '\n';
    }
    return text;
}

} // namespace llvos::cpu
