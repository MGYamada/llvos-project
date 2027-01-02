#include "LLO1Library.hpp"
#include <llvm/Bitcode/BitcodeReader.h>
#include <llvm/IR/DiagnosticInfo.h>
#include <llvm/IR/DiagnosticPrinter.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/Verifier.h>
#include <llvm/IRReader/IRReader.h>
#include <llvm/Linker/Linker.h>
#include <llvm/Support/MemoryBuffer.h>
#include <llvm/Support/SourceMgr.h>
#include <llvm/Support/raw_ostream.h>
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

void rejectDistributed(const llvm::AttributeList &attrs) {
    for (auto index : attrs.indexes())
        for (auto attr : attrs.getAttributes(index))
            if (attr.isStringAttribute() && reserved(attr.getKindAsString()))
                throw std::runtime_error("expected an ordinary calculation library, found a reserved LLVOS attribute");
}

struct Interfaces {
    std::string triple, layout;
    struct Symbol {
        llvm::FunctionType *type;
        bool defined;
    };
    std::map<std::string, Symbol> symbols;

    static void property(std::string &old, const std::string &value, const char *kind) {
        if (value.empty()) return;
        if (!old.empty() && old != value) throw std::runtime_error(std::string(kind) + " mismatch");
        old = value;
    }

    void add(llvm::Module &m) {
        property(triple, m.getTargetTriple().str(), "target triple");
        property(layout, m.getDataLayoutStr(), "data layout");
        if (!m.global_empty() || !m.alias_empty() || !m.ifunc_empty() || !m.getModuleInlineAsm().empty())
            throw std::runtime_error("expected only ordinary calculation functions in LLVM library");
        for (const auto &md : m.named_metadata())
            if (reserved(md.getName())) throw std::runtime_error("reserved LLVOS metadata");
        for (auto &f : m) {
            auto name = f.getName();
            auto label = "@" + name.str();
            if (reserved(name) || name.starts_with("llo.private."))
                throw std::runtime_error("expected an ordinary function, found reserved symbol " + label);
            rejectDistributed(f.getAttributes());
            if (name.starts_with("llvm.")) {
                if (name != "llvm.sqrt.f32" && name != "llvm.sqrt.f64")
                    throw std::runtime_error("unsupported intrinsic " + label);
                continue;
            }
            if ((!f.hasExternalLinkage() && !f.hasLocalLinkage()) || f.getAddressSpace() || f.isVarArg() ||
                f.getCallingConv() != llvm::CallingConv::C || !f.getAttributes().isEmpty())
                throw std::runtime_error("unsupported linkage, calling convention or attributes for " + label);
            if (!f.hasLocalLinkage()) {
                auto [it, fresh] = symbols.emplace(name.str(), Symbol{f.getFunctionType(), !f.isDeclaration()});
                if (!fresh) {
                    if (it->second.type != f.getFunctionType()) throw std::runtime_error("type mismatch for " + label);
                    if (it->second.defined && !f.isDeclaration()) throw std::runtime_error("duplicate definition " + label);
                    it->second.defined |= !f.isDeclaration();
                }
            }
            for (auto &block : f)
                for (auto &inst : block)
                    if (auto *call = llvm::dyn_cast<llvm::CallBase>(&inst)) {
                        rejectDistributed(call->getAttributes());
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
            abi.add(*inputs.back());
        } catch (const std::exception &e) {
            throw std::runtime_error(path + ": " + e.what());
        }
    }
    auto &linked = *inputs.front();
    for (auto &input : inputs) {
        if (!abi.triple.empty()) input->setTargetTriple(llvm::Triple(abi.triple));
        if (!abi.layout.empty()) input->setDataLayout(abi.layout);
    }
    for (size_t i = 1; i < inputs.size(); ++i)
        if (llvm::Linker::linkModules(linked, std::move(inputs[i])))
            throw std::runtime_error("LLVM link failed: " + why);
    verify(linked);
    std::string text;
    llvm::raw_string_ostream out(text);
    for (auto &f : linked) {
        if (f.isDeclaration()) continue;
        if (f.hasLocalLinkage()) {
            // A private helper is available through the module's own calls
            // only. Its imported name is outside the source namespace.
            f.setName("llo.private." + f.getName());
        }
    }
    for (auto &f : linked) {
        if (f.isDeclaration()) continue;
        // Stabilize implicit LLVM slot numbers, including the entry label of
        // a loop. The importer treats all blocks as explicitly named.
        for (auto &p : f.args()) if (!p.hasName()) p.setName("arg");
        for (auto &block : f) {
            if (!block.hasName()) block.setName("block");
            for (auto &inst : block)
                if (!inst.getType()->isVoidTy() && !inst.hasName()) inst.setName("value");
        }
        f.print(out);
        out << '\n';
    }
    return text;
}

} // namespace llvos::cpu
