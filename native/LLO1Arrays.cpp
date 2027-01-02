// Caller buffers and logical intervals. Only offsets, counts and typed
// element bytes are communicated. Host pointers always remain local.
#include "LLO1Runtime.hpp"
#include <lean/lean.h>
#include <llvm/ADT/ArrayRef.h>
#include <llvm/Support/SHA256.h>
#include <charconv>
#include <cstdio>
#include <sstream>
#include <stdexcept>

extern "C" lean_object *llvos_llo1_part(uint32_t, lean_object *);

namespace llvos::cpu {

std::string format(unsigned type, Word bits) {
    if (type != LLVOS_FLOAT && type != LLVOS_DOUBLE) return std::to_string(bits);
    char hex[24];
    std::snprintf(hex, sizeof(hex), "f0x%0*llx", type == LLVOS_FLOAT ? 8 : 16,
                  static_cast<unsigned long long>(bits));
    return hex;
}

void Runtime::configure(const std::string &layout, const char *option) {
    std::istringstream stream(layout);
    size_t count = 0, outputs = 0;
    stream >> entryName >> processes >> count >> outputs;
    params.resize(count);
    resultTypes.resize(outputs);
    results.resize(outputs);
    for (auto &type : resultTypes) stream >> type;
    for (auto &a : params) {
        stream >> a.name >> a.type >> a.access >> a.value >> a.whole;
        if (!a.whole || !a.value) continue;
        const auto w = width(a.type);
        if (!rank) a.buffers.emplace_back(a.value*w);
        for (Word i = 0; i < a.value; ++i) {
            Word x = 0;
            stream >> x;
            if (!rank) write(a.buffers.back().data() + i*w, w, x);
        }
        if (!rank) a.parts.push_back({0, a.value, a.buffers.back().data()});
    }
    size_t kernels = 0;
    stream >> kernels;
    kernelNames.resize(kernels);
    for (auto &name : kernelNames) stream >> name;
    if (!stream || !processes) throw std::runtime_error("invalid checked launch metadata");
    if (!option) return;
    const auto end = option + std::strlen(option);
    const auto entries = option == end ? 0 : 1 + std::count(option, end, ',');
    if (static_cast<Word>(entries) != processes)
        throw std::runtime_error("LLVOS_PLACEMENT needs one entry for each of " +
            std::to_string(processes) + " logical PID" + (processes == 1 ? "" : "s") + ", got " +
            std::to_string(entries) + (entries == 1 ? " entry" : " entries"));
    for (;;) {
        const auto stop = std::find(option, end, ',');
        int id;
        auto r = std::from_chars(option, stop, id);
        if (r.ec != std::errc{} || r.ptr != stop || id < 0 || id >= ranks)
            throw std::runtime_error("invalid LLVOS_PLACEMENT for PID " + std::to_string(placement.size()) +
                ": rank '" + std::string(option, stop) + "' outside MPI world of size " + std::to_string(ranks));
        placement.push_back(id);
        if (stop == end) break;
        option = stop + 1;
    }
}

void Runtime::bind(const llvos_call &call) {
    size_t count = 0;
    for (auto &p : params) {
        if (p.access == LLVOS_ACCESS_SCALAR) continue;
        ++count;
        const llvos_array *a = nullptr;
        for (size_t i = 0; i < call.array_count; ++i)
            if (p.name == call.arrays[i].name) a = &call.arrays[i];
        if (!a || p.whole || p.value != a->length || p.access != a->access || p.type != a->type ||
            (a->part_count && !a->parts))
            throw std::runtime_error("external array signature mismatch");
        if (a->part_count) p.parts.assign(a->parts, a->parts + a->part_count);
    }
    if (count != call.array_count || results.size() != call.result_count ||
        (call.result_count && !call.results))
        throw std::runtime_error("invalid array or result count");
}

void Runtime::addPart(const std::string &description) {
    const auto eq = description.find('='), colon = description.find(':');
    if (eq == std::string::npos || colon == std::string::npos || colon <= eq + 1)
        throw std::runtime_error("expected --llvos-part=NAME=START:[VALUES]");
    const auto name = description.substr(0, eq);
    auto it = std::find_if(params.begin(), params.end(), [&](auto &p) { return p.name == name; });
    if (it == params.end() || it->access == LLVOS_ACCESS_SCALAR || it->whole)
        throw std::runtime_error("part requires a separate array length argument");
    Word start = 0;
    auto end = description.data() + colon;
    auto parsed = std::from_chars(description.data() + eq + 1, end, start);
    if (parsed.ec != std::errc{} || parsed.ptr != end)
        throw std::runtime_error("invalid external interval offset");
    auto res = llvos_llo1_part(it->type, lean_mk_string(end+1));
    std::string text(lean_string_cstr(lean_ctor_get(res, 0)));
    bool ok = lean_obj_tag(res);
    lean_dec_ref(res);
    if (!ok) throw std::runtime_error(text);
    std::istringstream input(text);
    const auto w = width(it->type);
    auto &data = it->buffers.emplace_back();
    Word v;
    while (input >> v) {
        size_t n = data.size();
        data.resize(n+w);
        write(data.data()+n, w, v);
    }
    it->parts.push_back({start, data.size()/w, data.data()});
}

// Stream caller intervals in global order, also hashing every byte for
// Trace replay. A part can cross multiple logical processes. No rank
// needs a whole-array staging buffer to receive or return those parts.
void Runtime::transfer(Parameter &p, bool importing) {
    llvm::SHA256 sha;
    std::array<Byte, 65536> block;
    const auto w = width(p.type);
    for (const auto &part : p.intervals) {
        partitions(p.value, part.start, part.count, [&](Word pos, Word count, int owner) {
            auto *local = rank == owner ? p.root->at(pos) : nullptr;
            auto *caller = part.local ? part.local + (pos - part.start)*w : nullptr;
            auto *src = importing ? caller : local;
            auto *dst = importing ? local : caller;
            for (size_t off = 0; off < count*w; off += block.size()) {
                const auto n = std::min<size_t>(block.size(), count*w - off);
                if (src) std::memcpy(block.data(), src + off, n);
                broadcast(block.data(), n, importing ? part.rank : owner);
                if (dst) std::memcpy(dst + off, block.data(), n);
                if (trace) sha.update(llvm::ArrayRef<Byte>(block.data(), n));
                if (!importing && !p.display.empty())
                    std::memcpy(p.display.data() + pos*w + off, block.data(), n);
            }
        });
    }
    if (trace) p.digest = sha.final();
}

bool Runtime::importArrays(bool dump) {
    if (!prepare([&] {
        struct Memory { uintptr_t first, last; bool writable; };
        std::vector<Memory> regions;
        for (auto &p : params) {
            if (p.access == LLVOS_ACCESS_SCALAR) continue;
            const auto w = width(p.type);
            for (const auto &part : p.parts) {
                if (!part.data || !part.count || part.start > p.value || part.count > p.value - part.start)
                    throw std::runtime_error("invalid interval");
                const auto first = reinterpret_cast<uintptr_t>(part.data);
                if (part.count > (UINTPTR_MAX - first)/w)
                    throw std::runtime_error("invalid buffer length");
                Memory m{first, first + part.count*w, p.access == LLVOS_ACCESS_MUT};
                for (auto &r : regions)
                    if ((m.writable || r.writable) && m.first < r.last && r.first < m.last)
                        throw std::runtime_error("mutable alias");
                regions.push_back(m);
            }
            if (dump && !rank && p.access == LLVOS_ACCESS_MUT) p.display.resize(p.value*w);
            p.handle = create(p.value, p.type, 0);
            p.root = p.handle->root;
        }
    })) {
        error = "invalid external interval, mutable alias or buffer allocation failure";
        return false;
    }

    for (auto &p : params) {
        if (p.access == LLVOS_ACCESS_SCALAR) continue;
        auto &intervals = p.intervals;
        for (int root = 0; root < ranks; ++root) {
            Word n = p.parts.size();
            MPI_Bcast(&n, 1, MPI_UINT64_T, root, comm);
            if (!prepare([&] { intervals.reserve(intervals.size()+n); })) {
                error = "interval allocation failed";
                return false;
            }
            for (Word i = 0; i < n; ++i) {
                Word coords[2] = {};
                if (root == rank) {
                    coords[0] = p.parts[i].start;
                    coords[1] = p.parts[i].count;
                }
                MPI_Bcast(coords, 2, MPI_UINT64_T, root, comm);
                auto *local = root == rank ? static_cast<Byte *>(p.parts[i].data) : nullptr;
                intervals.push_back({coords[0], coords[1], root, local});
            }
        }
        std::sort(intervals.begin(), intervals.end(), [](const auto &a, const auto &b) {
            return a.start < b.start;
        });
        Word end = 0;
        for (auto &part : intervals) {
            if (part.start != end) {
                error = "external intervals overlap or leave a gap";
                return false;
            }
            end += part.count;
        }
        if (end != p.value) {
            error = "external intervals do not cover the whole array";
            return false;
        }
        transfer(p, true);
    }
    return true;
}

// Split pieces need not be merged by a caller. Root storage survives
// regardless of which handles are still live at return or on failure.
void Runtime::exportArrays() {
    for (auto &p : params) {
        if (p.access != LLVOS_ACCESS_MUT) continue;
        transfer(p, false);
    }
}

} // namespace llvos::cpu
