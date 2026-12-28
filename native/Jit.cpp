#include "Jit.hpp"
#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/IRReader.h>
#include <llvm-c/Target.h>
#include <llvm-c/Transforms/PassBuilder.h>
#include <fstream>
#include <map>
#include <memory>
#include <set>
#include <string_view>
#include <cstdio>
#include <cstdlib>
#include <type_traits>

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

// The generated compute symbols have numeric suffixes. Collect only
// definitions, and only when a rank dump has explicitly been requested.
struct KernelInfo {
    size_t instructions = 0;
    std::set<std::string> calls;
};
using Functions = std::map<std::string, KernelInfo>;

static Functions snapshot(LLVMModuleRef module) {
    Functions result;
    for (auto f = LLVMGetFirstFunction(module); f; f = LLVMGetNextFunction(f)) {
        if (LLVMIsDeclaration(f) || !kernel(f, true)) continue;
        const std::string name = LLVMGetValueName(f);
        if (name.find_first_not_of("abcdefghijklmnopqrstuvwxyz0123456789") != name.npos)
            throw std::runtime_error("unexpected generated kernel name");
        auto &entry = result[name];
        for (auto b = LLVMGetFirstBasicBlock(f); b; b = LLVMGetNextBasicBlock(b)) {
            for (auto i = LLVMGetFirstInstruction(b); i; i = LLVMGetNextInstruction(i)) {
                ++entry.instructions;
                if (!LLVMIsACallInst(i)) continue;
                auto target = LLVMGetCalledValue(i);
                if (LLVMIsAFunction(target) && kernel(target, true))
                    entry.calls.emplace(LLVMGetValueName(target));
            }
        }
    }
    return result;
}

struct Observation {
    Functions before;
    std::map<std::string, std::set<std::string>> inlinedInto;
    const char *pipeline = "";
    std::set<std::string> targets;

    // A disappearing definition alone is insufficient evidence. Compare
    // direct calls immediately around always-inline. Address-taken spawn
    // workers may survive while their bulk calls are inlined.
    void recordInlining(const Functions &middle) {
        for (const auto &[caller, f] : before) {
            auto found = middle.find(caller);
            if (found == middle.end()) continue;
            for (const auto &callee : f.calls)
                if (!found->second.calls.count(callee)) inlinedInto[callee].insert(caller);
        }
    }
};

static void optimize(LLVMModuleRef module, bool o2, Observation *record) {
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
    std::unique_ptr<std::remove_pointer_t<LLVMTargetMachineRef>, decltype(&LLVMDisposeTargetMachine)>
        targetOwner(machine, LLVMDisposeTargetMachine);
    std::unique_ptr<std::remove_pointer_t<LLVMPassBuilderOptionsRef>, decltype(&LLVMDisposePassBuilderOptions)>
        options(LLVMCreatePassBuilderOptions(), LLVMDisposePassBuilderOptions);
    auto failure = LLVMRunPasses(module, "always-inline", machine, options.get());
    const char *pipeline = o2 ?
        "function-simplification<O2>,loop-simplify,loop-vectorize,slp-vectorizer,"
        "instcombine<no-verify-fixpoint>,simplifycfg" :
        "instcombine<no-verify-fixpoint>,simplifycfg,loop-simplify,loop-vectorize,"
        "instcombine<no-verify-fixpoint>,simplifycfg";
    // Inlining can remove internal workers. Enumerate live functions afterwards.
    if (record && !failure) {
        record->recordInlining(snapshot(module));
        record->pipeline = pipeline;
    }
    for (auto f = LLVMGetFirstFunction(module); f && !failure; f = LLVMGetNextFunction(f)) {
        if (!kernel(f, o2)) continue;
        if (record) record->targets.emplace(LLVMGetValueName(f));
        failure = LLVMRunPassesOnFunction(f, pipeline, machine, options.get());
    }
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

static void writeObservation(const char *dir, const World &world, const Program &program, const std::string &domains,
                             const Observation &record, const Functions &after) {
    auto path = std::string(dir) + "/rank-" + std::to_string(world.rank) + ".jit.json";
    std::ofstream out(path);
    out << "{\"version\":1,\"size\":" << world.size << ",\"rank\":" << world.rank
        << ",\"domains\":" << domains << ",\"policy\":\"" << (program.o2 ? "O2" : "default") << "\",\"pipeline\":\""
        << record.pipeline << "\",\"functions\":[";
    bool first = true;
    for (const auto &[name, entry] : record.before) {
        if (!first) out << ',';
        first = false;
        out << "{\"name\":\"@" << name << "\",\"before\":" << entry.instructions << ",\"after\":";
        auto live = after.find(name);
        if (live == after.end()) out << "null";
        else out << live->second.instructions;
        out << ",\"pipelineApplied\":" << (record.targets.count(name) ? "true" : "false")
            << ",\"inlinedInto\":[";
        auto users = record.inlinedInto.find(name);
        if (users != record.inlinedInto.end()) {
            bool comma = false;
            for (const auto &caller : users->second) {
                if (comma) out << ',';
                out << "\"@" << caller << '"';
                comma = true;
            }
        }
        out << "]}";
    }
    // The exact canonical image ties observations to their launch, even
    // when multiple programs use the same generated symbol numbers.
    out << "],\"image\":" << program.image << "}\n";
    out.close();
    if (!out) throw std::runtime_error("cannot write " + path);
}

Entry Jit::prepare(const std::string &ir, const Program &program, const World &world,
                   const std::string &domains) {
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
        const auto *dir = std::getenv("LLVOS_JIT_DUMP");
        const bool recording = dir && *dir;
        Observation record;
        dump(module, world.rank, "before");
        if (recording) record.before = snapshot(module);
        optimize(module, program.o2, recording ? &record : nullptr);
        message = nullptr;
        if (LLVMVerifyModule(module, LLVMReturnStatusAction, &message)) {
            const std::string reason(message);
            LLVMDisposeMessage(message);
            throw std::runtime_error("invalid optimized module: " + reason);
        }
        LLVMDisposeMessage(message);
        dump(module, world.rank, "after");
        if (recording) writeObservation(dir, world, program, domains, record, snapshot(module));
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
