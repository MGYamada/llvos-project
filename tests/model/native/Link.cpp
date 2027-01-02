#include "Bitcode.hpp"
#include "Command.hpp"
#include "Detection.hpp"
#include "ToolInput.hpp"
#include <llvm-c/Analysis.h>
#include <llvm-c/IRReader.h>
#include <llvm-c/Linker.h>
#include <algorithm>
#include <map>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <type_traits>

namespace llvos::cli {
namespace {

using Module = std::unique_ptr<std::remove_pointer_t<LLVMModuleRef>, decltype(&LLVMDisposeModule)>;
using Context = std::unique_ptr<std::remove_pointer_t<LLVMContextRef>, decltype(&LLVMContextDispose)>;

std::string take(char *s) {
    if (!s) return "LLVM link error";
    std::string result(s);
    LLVMDisposeMessage(s);
    return result;
}

void diagnostic(LLVMDiagnosticInfoRef info, void *data) {
    if (LLVMGetDiagInfoSeverity(info) == LLVMDSError)
        *static_cast<std::string *>(data) = take(LLVMGetDiagInfoDescription(info));
}

void verify(LLVMModuleRef m) {
    char *why = nullptr;
    if (LLVMVerifyModule(m, LLVMReturnStatusAction, &why))
        throw std::runtime_error(take(why));
    LLVMDisposeMessage(why);
}

Module parse(LLVMContextRef context, const std::string &name, const std::string &data) {
    auto buffer = LLVMCreateMemoryBufferWithMemoryRange(data.c_str(), data.size(), name.c_str(), 1);
    char *why = nullptr;
    LLVMModuleRef raw = nullptr;
    bool failed = LLVMParseIRInContext2(context, buffer, &raw, &why);
    LLVMDisposeMemoryBuffer(buffer);
    if (failed) throw std::runtime_error(take(why));
    Module module(raw, LLVMDisposeModule);
    verify(raw);
    if (LLVMGetNamedGlobal(raw, programName))
        throw std::runtime_error("cannot link a distributed image. Supply the original @boot source");
    for (auto g = LLVMGetFirstGlobal(raw); g; g = LLVMGetNextGlobal(g))
        if (const char *section = LLVMGetSection(g); section && std::string_view(section) == programSection)
            throw std::runtime_error("reserved LLVOS program section in LLVM input");
    if (LLVMGetFirstGlobalAlias(raw) || LLVMGetFirstGlobalIFunc(raw))
        throw std::runtime_error("aliases and indirect functions are unsupported in worker libraries");
    return module;
}

struct Property {
    std::string value, file;
    void add(const char *label, const char *s, const std::string &path) {
        if (!s || !*s) return;
        if (!value.empty() && value != s)
            throw std::runtime_error(std::string(label) + " mismatch with " + file +
                                     " (" + value + " vs " + s + ")");
        value = s;
        file = path;
    }
};

// Linker resolution on its own can discard a declaration or coalesce
// globals. Compare the original public interfaces before consuming any IR.
struct Interface {
    Property triple, layout;
    struct Symbol {
        LLVMTypeRef type;
        unsigned addressSpace;
        unsigned convention;
        bool defined;
        std::string file;
    };
    std::map<std::string, Symbol> symbols;
    std::map<std::string, std::string> privateWorkers;

    void add(LLVMValueRef v, const std::string &file, bool library) {
        size_t n = 0;
        const char *s = LLVMGetValueName2(v, &n);
        if (!n) return;
        const std::string name(s, n);
        bool function = LLVMIsAFunction(v);
        const auto linkage = LLVMGetLinkage(v);
        if (linkage == LLVMPrivateLinkage || linkage == LLVMInternalLinkage) {
            if (library && function) privateWorkers.emplace(name, file);
            return;
        }
        // LLVM appends these tables by concatenating arrays of varying sizes.
        if (linkage == LLVMAppendingLinkage && name.rfind("llvm.", 0) == 0) return;
        Symbol current{LLVMGlobalGetValueType(v), LLVMGetPointerAddressSpace(LLVMTypeOf(v)),
                       function ? LLVMGetFunctionCallConv(v) : 0, !LLVMIsDeclaration(v), file};
        auto [it, inserted] = symbols.emplace(name, current);
        if (inserted) return;
        auto &old = it->second;
        auto error = [&](const std::string &why) {
            throw std::runtime_error(why + " for @" + name + " (also in " + old.file + ")");
        };
        if (current.type != old.type || current.addressSpace != old.addressSpace) error("type mismatch");
        if (current.convention != old.convention) error("calling convention mismatch");
        if (current.defined && old.defined) error("duplicate definition");
        if (current.defined) old = current;
    }

    void check(LLVMModuleRef m, const std::string &name, bool library) {
        triple.add("target triple", LLVMGetTarget(m), name);
        layout.add("data layout", LLVMGetDataLayoutStr(m), name);
        for (auto f = LLVMGetFirstFunction(m); f; f = LLVMGetNextFunction(f)) add(f, name, library);
        for (auto g = LLVMGetFirstGlobal(m); g; g = LLVMGetNextGlobal(g)) add(g, name, library);
    }
};

} // namespace

std::string linkWorkers(const Args &args, std::string &output) {
    Args inputs;
    bool positional = false, stdinSeen = false;
    for (size_t i = 1; i < args.size(); ++i) {
        const auto &arg = args[i];
        if (!positional && arg == "--") { positional = true; continue; }
        if (!positional && (arg == "-o" || arg.rfind("-o=", 0) == 0)) {
            if (!output.empty()) throw std::runtime_error("duplicate -o");
            if (arg == "-o" && i + 1 == args.size()) throw std::runtime_error("missing output after -o");
            output = arg == "-o" ? args[++i] : arg.substr(3);
            if (output.empty()) throw std::runtime_error("empty output name");
            continue;
        }
        if (!positional && arg.size() > 1 && arg.front() == '-')
            throw std::runtime_error("unsupported option " + arg);
        if (arg == "-" && stdinSeen) throw std::runtime_error("stdin can only be read once");
        stdinSeen |= arg == "-";
        inputs.push_back(arg);
    }
    if (inputs.size() < 2)
        throw std::runtime_error("expected one @boot source and at least one LLVM library");
    if (output.empty()) output = "-";
    std::string why, names, entryName;
    Context context(LLVMContextCreate(), LLVMContextDispose);
    LLVMContextSetDiagnosticHandler(context.get(), diagnostic, &why);
    std::vector<Module> modules;
    LinkParts parts;
    Interface abi;
    size_t entry = 0;
    for (const auto &file : inputs) {
        try {
            std::error_code ec;
            if (output != "-" && file != "-" && fs::equivalent(file, output, ec))
                throw std::runtime_error("refusing to overwrite an input");
            std::string bytes = readInput(file);
            const bool boot = isSource(bytes);
            if (boot) {
                if (!entryName.empty()) throw std::runtime_error("multiple @boot sources including " + entryName);
                entry = modules.size();
                entryName = file;
                parts = splitEntry(bytes);
                bytes = std::move(parts.ir);
            }
            modules.push_back(parse(context.get(), file, bytes));
            abi.check(modules.back().get(), file, !boot);
            names += (names.empty() ? "" : ", ") + file;
        } catch (const std::exception &e) {
            throw std::runtime_error(file + ": " + e.what());
        }
    }
    if (entryName.empty()) throw std::runtime_error(names + ": missing define llo @boot");
    const auto dest = modules[entry].get();
    std::istringstream calls(parts.calls);
    for (std::string fn; std::getline(calls, fn);) {
        const auto name = fn.substr(1);
        const auto local = abi.privateWorkers.find(name);
        auto ext = abi.symbols.find(name);
        if (local != abi.privateWorkers.end() && (ext == abi.symbols.end() || !ext->second.defined) &&
            !LLVMGetNamedFunction(dest, name.c_str()))
            throw std::runtime_error(entryName + ": " + fn + " is private to " + local->second);
    }
    try {
        // Explicit properties are inherited by modules without a target.
        for (auto &m : modules) {
            if (!abi.triple.value.empty()) LLVMSetTarget(m.get(), abi.triple.value.c_str());
            if (!abi.layout.value.empty()) LLVMSetDataLayout(m.get(), abi.layout.value.c_str());
        }
        for (size_t i = 0; i < modules.size(); ++i) {
            if (i == entry) continue;
            // LLVMLinkModules2 consumes the source on both success and failure.
            if (LLVMLinkModules2(dest, modules[i].release()))
                throw std::runtime_error(inputs[i] + ": " + (why.empty() ? "LLVM link failed" : why));
        }
        verify(dest);
        std::string notes;
        auto program = compileSource(parts.entry + "\n" + take(LLVMPrintModuleToString(dest)), &notes);
        checkProgram(program);
        Bitcode carrier;
        carrier.create(program, entryName, notes);
        return carrier.ir();
    } catch (const std::exception &e) {
        throw std::runtime_error(names + ": " + e.what());
    }
}

} // namespace llvos::cli
