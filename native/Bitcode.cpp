#include "Bitcode.hpp"
#include "Detection.hpp"
#include <llvm-c/Analysis.h>
#include <llvm-c/IRReader.h>
#include <stdexcept>

namespace llvos {
namespace {

constexpr auto name = programName;
constexpr auto section = programSection;
constexpr std::string_view magic = "LLVOS|";
constexpr auto callTable = "llvos.calls.v1";

[[noreturn]] void invalid(const std::string &reason) {
    throw std::runtime_error("invalid LLVOS bitcode: " + reason +
                             ". Reassemble the source with llvos-as");
}

std::string pack(const Program &program) {
    return std::string(LLVOS_IMAGE_PREFIX) + spec(program.policy).tag + "|" +
           std::to_string(program.image.size()) + "|" + program.image;
}

// Bound recursion before calling the Lean JSON reader on a native thread.
// Leave syntax and schema checking to the reader, including escaped strings.
void checkDepth(std::string_view image) {
    unsigned depth = 0;
    bool quoted = false, escaped = false;
    for (const char c : image) {
        if (escaped) escaped = false;
        else if (quoted && c == '\\') escaped = true;
        else if (c == '"') quoted = !quoted;
        else if (!quoted && (c == '[' || c == '{')) {
            if (++depth > 64) invalid("image nested too deeply");
        } else if (!quoted && (c == ']' || c == '}') && depth) --depth;
    }
}

Program unpack(std::string_view bytes) {
    auto field = [&]() {
        const auto end = bytes.find('|');
        if (end == bytes.npos) invalid("truncated header");
        auto part = bytes.substr(0, end);
        bytes.remove_prefix(end + 1);
        return part;
    };
    if (field() != "LLVOS") invalid("missing signature");
    if (field() != "IMAGE" || field() != std::to_string(LLVOS_GENERATION) ||
        field() != std::to_string(LLVOS_IMAGE)) invalid("unsupported generation or Image version");
    const auto policy = field(), size = field();
    std::optional<Policy> selection;
    for (const auto &p : policies)
        if (policy.size() == 1 && policy.front() == p.tag) selection = p.value;
    if (!selection) invalid("unknown JIT policy");
    if (size != std::to_string(bytes.size()) || bytes.empty()) invalid("wrong image length");
    if (bytes.find('\0') != bytes.npos) invalid("embedded zero byte");
    checkDepth(bytes);
    Program program{std::string(bytes), *selection};
    if (!program.isTemplate())
        invalid("wrong program kind");
    return program;
}

std::string take(char *message) {
    if (!message) return "invalid LLVM module";
    std::string result(message);
    LLVMDisposeMessage(message);
    return result;
}

} // namespace

Bitcode::~Bitcode() {
    if (module) LLVMDisposeModule(module);
    if (context) LLVMContextDispose(context);
}

void Bitcode::verify() const {
    char *message = nullptr;
    if (LLVMVerifyModule(module, LLVMReturnStatusAction, &message)) invalid(take(message));
    LLVMDisposeMessage(message);
}

std::optional<Program> Bitcode::read(const std::string &bytes) {
    if (!mightBeModule(bytes)) return {};
    context = LLVMContextCreate();
    auto buffer = LLVMCreateMemoryBufferWithMemoryRange(bytes.c_str(), bytes.size(), "<input>", 1);
    char *message = nullptr;
    const bool failed = LLVMParseIRInContext2(context, buffer, &module, &message);
    LLVMDisposeMemoryBuffer(buffer);
    if (failed) {
        if (bytes.find(name) != bytes.npos && (bytes.find(section) != bytes.npos ||
            (bitcodeMagic(bytes) && bytes.find("llvm.used") != bytes.npos)))
            invalid(take(message));
        LLVMDisposeMessage(message);
        return {};
    }
    std::optional<Program> result;
    for (auto g = LLVMGetFirstGlobal(module); g; g = LLVMGetNextGlobal(g)) {
        const auto init = LLVMGetInitializer(g);
        std::string_view data;
        if (init && LLVMIsConstantString(init)) {
            size_t length = 0;
            const char *p = LLVMGetAsString(init, &length);
            data = {p, length};
        }
        const char *placement = LLVMGetSection(g);
        const bool tagged = placement && std::string_view(placement) == section;
        const bool named = g == LLVMGetNamedGlobal(module, name);
        const bool marked = data.substr(0, magic.size()) == magic;
        // Two independent markers distinguish a malformed LLVOS module
        // from an ordinary LLVM global that shares just one marker.
        if (int(tagged) + int(named) + int(marked) < 2) continue;
        if (carrier) invalid("multiple distributed programs in one module");
        if (!tagged || !named || !LLVMIsGlobalConstant(g) || LLVMIsThreadLocal(g) ||
            LLVMGetLinkage(g) != LLVMPrivateLinkage || data.empty())
            invalid("malformed program constant");
        carrier = g;
        result = unpack(data);
    }
    if (!carrier) return {};
    verify();
    const auto used = LLVMGetNamedGlobal(module, "llvm.used");
    const auto refs = used ? LLVMGetInitializer(used) : nullptr;
    if (refs && LLVMGetLinkage(used) == LLVMAppendingLinkage) {
        for (int i = 0; i < LLVMGetNumOperands(refs); ++i)
            if (LLVMGetOperand(refs, i) == carrier) return result;
    }
    invalid("missing @llvm.used reference");
}

// Only the inspection command reads these optional display hints. Invalid
// metadata must not affect program admission or the unpack framing.
std::string_view Bitcode::callNotes() const {
    if (LLVMGetNamedMetadataNumOperands(module, callTable) != 1) return {};
    LLVMValueRef node = nullptr, value = nullptr;
    LLVMGetNamedMetadataOperands(module, callTable, &node);
    if (!node || LLVMGetMDNodeNumOperands(node) != 1) return {};
    LLVMGetMDNodeOperands(node, &value);
    if (!value || !LLVMIsAMDString(value)) return {};
    unsigned count = 0;
    const char *bytes = LLVMGetMDString(value, &count);
    if (!bytes || !count) return {};
    const std::string_view text(bytes, count);
    for (unsigned char c : text)
        if (c < ' ' || c > '~') return {};
    try { checkDepth(text); }
    catch (const std::runtime_error &) { return {}; }
    return text;
}

void Bitcode::create(const Program &program, const std::string &source, const std::string &calls) {
    context = LLVMContextCreate();
    module = LLVMModuleCreateWithNameInContext("llvos", context);
    LLVMSetSourceFileName(module, source.data(), source.size());
    const auto data = pack(program);
    const auto init = LLVMConstStringInContext2(context, data.data(), data.size(), 1);
    carrier = LLVMAddGlobal(module, LLVMTypeOf(init), name);
    LLVMSetInitializer(carrier, init);
    LLVMSetGlobalConstant(carrier, 1);
    LLVMSetLinkage(carrier, LLVMPrivateLinkage);
    LLVMSetSection(carrier, section);
    auto refs = LLVMConstArray2(LLVMPointerTypeInContext(context, 0), &carrier, 1);
    auto used = LLVMAddGlobal(module, LLVMTypeOf(refs), "llvm.used");
    LLVMSetInitializer(used, refs);
    LLVMSetLinkage(used, LLVMAppendingLinkage);
    LLVMSetSection(used, "llvm.metadata");
    if (!calls.empty()) {
        auto text = LLVMMDStringInContext2(context, calls.data(), calls.size());
        auto node = LLVMMDNodeInContext2(context, &text, 1);
        LLVMAddNamedMetadataOperand(module, callTable, LLVMMetadataAsValue(context, node));
    }
    verify();
}

void Bitcode::setPolicy(const Program &program) {
    const auto data = pack(program);
    const auto value = LLVMConstStringInContext2(context, data.data(), data.size(), 1);
    if (LLVMTypeOf(value) != LLVMTypeOf(LLVMGetInitializer(carrier)))
        invalid("changed image length");
    LLVMSetInitializer(carrier, value);
    verify();
}

std::string Bitcode::ir() const {
    return take(LLVMPrintModuleToString(module));
}

} // namespace llvos
