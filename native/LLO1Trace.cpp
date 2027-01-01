#include "LLO1Trace.hpp"
#include <llvm/Support/SHA256.h>
#include <llvm/Support/raw_ostream.h>
#include <cerrno>
#include <fcntl.h>
#include <fstream>
#include <stdexcept>
#include <system_error>
#include <unistd.h>

namespace llvos::cpu {
namespace json = llvm::json;
namespace {

std::string digest(llvm::StringRef data) {
    llvm::SHA256 sha;
    sha.update(data);
    constexpr char hex[] = "0123456789abcdef";
    std::string result;
    result.reserve(64);
    for (const auto b : sha.final()) {
        result += hex[b >> 4];
        result += hex[b & 15];
    }
    return result;
}

std::string hashArray(const Parameter &p) {
    // The CPU ABI lays out natural-width words in little-endian order.
    // Hash every byte, including unread inputs and all NaN payloads.
    const auto &bytes = p.assembled;
    if (bytes.empty()) return digest("");
    return digest({reinterpret_cast<const char *>(bytes.data()), bytes.size()});
}

void save(const std::string &path, json::Object record) {
    std::string text;
    llvm::raw_string_ostream out(text);
    out << json::Value(std::move(record)) << '\n';
    int fd = ::open(path.c_str(), O_CREAT | O_EXCL | O_WRONLY | O_CLOEXEC, 0600);
    if (fd < 0) throw std::system_error(errno, std::generic_category(), "cannot create Trace");
    bool ok = true;
    for (size_t i = 0; i < text.size();) {
        auto written = ::write(fd, text.data()+i, text.size()-i);
        if (written < 0 && errno == EINTR) continue;
        if (written <= 0) { ok = false; break; }
        i += written;
    }
    if (::close(fd)) ok = false;
    if (!ok) {
        ::unlink(path.c_str());
        throw std::runtime_error("cannot write Trace");
    }
}

} // namespace

void Trace::open(Runtime &rt, const std::string &file, bool checking) {
    path = file;
    replay = checking;
    rt.trace = this;
    if (!replay) {
        if (::access(path.c_str(), F_OK) == 0) throw std::runtime_error("Trace output already exists");
        return;
    }
    std::ifstream in(path, std::ios::binary);
    if (!in) throw std::runtime_error("cannot open Trace");
    std::string text(std::istreambuf_iterator<char>(in), {});
    auto parsed = json::parse(text);
    if (!parsed) {
        llvm::consumeError(parsed.takeError());
        throw std::runtime_error("invalid Trace JSON");
    }
    auto *obj = parsed->getAsObject();
    if (!obj || obj->getString("format") != LLVOS_TRACE_FORMAT ||
        obj->getInteger("generation") != LLVOS_GENERATION || obj->getInteger("trace") != LLVOS_TRACE)
        throw std::runtime_error("unsupported LLO generation or Trace version");
    if (obj->getInteger("runtime").value_or(0) < 1 || obj->getInteger("image").value_or(0) < 1)
        throw std::runtime_error("invalid Trace provenance");
    auto *inputs = obj->getObject("inputs");
    const auto *layout = inputs ? inputs->getArray("placement") : nullptr;
    if (!layout || layout->size() != rt.processes)
        throw std::runtime_error("Trace logical process count mismatch");
    if (rt.placement.empty()) {
        for (const auto &x : *layout) {
            auto id = x.getAsInteger();
            if (!id || *id < 0 || *id >= rt.ranks) throw std::runtime_error("invalid Trace placement");
            rt.placement.push_back(static_cast<int>(*id));
        }
    }
    expected = std::move(*obj);
}

void Trace::begin(const Runtime &rt, const std::string &logicalIR) {
    json::Array placement, parameters;
    for (Word pid = 0; pid < rt.processes; ++pid) placement.emplace_back(rt.host(pid));
    for (const auto &p : rt.params) {
        json::Object param{{"name", p.name}, {"type", p.type}, {"access", p.access}};
        if (p.access == LLVOS_ACCESS_SCALAR) param["bits"] = std::to_string(p.value);
        else {
            param["length"] = p.value;
            param["sha256"] = hashArray(p);
        }
        parameters.emplace_back(std::move(param));
    }
    json::Object input{{"entry", rt.entryName}, {"program", digest(logicalIR)},
                       {"ranks", rt.ranks}, {"processes", rt.processes}, {"limit", rt.limit},
                       {"placement", std::move(placement)}, {"parameters", std::move(parameters)}};
    if (replay && !(input == *expected.getObject("inputs")))
        throw std::runtime_error("Trace input mismatch before execution");
    record = json::Object{{"format", LLVOS_TRACE_FORMAT}, {"generation", LLVOS_GENERATION},
                          {"trace", LLVOS_TRACE}, {"runtime", LLVOS_RUNTIME}, {"image", LLVOS_IMAGE},
                          {"inputs", std::move(input)}};
}

void Runtime::event(const char *name, std::initializer_list<Word> args) noexcept {
    if (!trace || trace->failed) return;
    try {
        json::Array row;
        row.emplace_back(llvm::StringRef(name));
        for (auto arg : args) row.emplace_back(arg);
        trace->events.emplace_back(std::move(row));
    } catch (...) {
        // Never throw through generated LLVM code or diverge at a collective.
        trace->failed = true;
    }
}

void Trace::finish(const Runtime &rt) {
    if (failed) throw std::runtime_error("Trace event recording failed");
    json::Array scalars, arrays;
    if (!rt.error) {
        for (size_t i = 0; i < rt.results.size(); ++i)
            scalars.emplace_back(json::Object{{"type", rt.resultTypes[i]}, {"bits", std::to_string(rt.results[i])}});
    }
    for (const auto &p : rt.params)
        if (p.access == LLVOS_ACCESS_MUT)
            arrays.emplace_back(json::Object{{"name", p.name}, {"sha256", hashArray(p)}});
    record["events"] = std::move(events);
    record["results"] = std::move(scalars);
    record["arrays"] = std::move(arrays);
    record["error"] = rt.message();
    if (replay) {
        // Only the generation and Trace version gate replay. The producer's
        // runtime and Image version are retained as provenance.
        expected["runtime"] = LLVOS_RUNTIME;
        expected["image"] = LLVOS_IMAGE;
        if (!(expected == record)) throw std::runtime_error("Trace execution mismatch");
    } else if (!rt.rank) save(path, std::move(record));
}

} // namespace llvos::cpu
