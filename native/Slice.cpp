#include "Memory.hpp"
#include <algorithm>
#include <cinttypes>
#include <cstdio>

namespace llvos {
namespace {
constexpr Word read = LLVOS_ACCESS_READ, write = LLVOS_ACCESS_WRITE, add = LLVOS_ACCESS_ADD;
constexpr Word chunk = 65536;
constexpr int sliceTag = 8;
}

void Memory::lend(Word id, const Word *d) {
    auto &arena = arenas.at(d[2]);
    require(d[3] <= add && d[5] <= f64 && d[6] > 0, "invalid slice type or length");
    auto [it, fresh] = slices.emplace(id, SliceArgument{d[8], id, d[3], d[4], d[5], d[6], &arena, {}, {}});
    require(fresh, "slice argument already borrowed");
    auto &s = it->second;
    Word remaining = d[6];
    for (Word i = 0; i < d[7]; ++i) {
        const Word *row = d + 9 + 3 * i;
        require(row[0] < static_cast<Word>(world.size) && row[2] && row[2] <= remaining,
                "invalid slice fragment");
        const int owner = static_cast<int>(row[0]);
        if (owner == world.rank)
            require(row[1] <= arena.size && row[2] <= arena.size - row[1],
                    "slice fragment outside allocation");
        s.parts.push_back({owner, row[1], row[2], 0});
        remaining -= row[2];
    }
    require(!remaining, "incomplete slice coverage");
    life.event("window", step, id, arena.region, s.right, s.group);
    trace.event("slice-open", step, id, arena.region, s.right, s.group, s.type, d[6]);
}

// All ranks follow identical shard and argument order. Only the owner of
// the first output evaluates a lane. Secondary outputs can have a different
// physical layout, for example when using disjoint slices of one allocation.
void Memory::dispatch(Word first, Word arity, Word count, const Word *access, RangeWorker kernel) {
    std::vector<Word> lengths;
    std::vector<const Word *> inputs(arity);
    std::vector<SliceArgument *> outputs;
    for (Word i = 0; i < arity; ++i) {
        auto &s = slices.at(first + i);
        require(!s.returned, "slice argument already returned");
        lengths.push_back(s.length);
        if (s.right != read) outputs.push_back(&s);
    }
    for (Word i = 0; i < arity; ++i) lengths.push_back(slices.at(first + i).base);
    lengths.insert(lengths.end(), access + arity, access + arity + count);
    require(!outputs.empty(), "missing slice output");
    const auto &main = *outputs.front();
    const Word width = main.length;
    const auto owned = [&](const SliceArgument &s) {
        Word n = 0;
        for (const auto &f : s.parts) if (f.rank == world.rank) n += f.length;
        return n;
    };
    // An idle rank participates in the same collective sequence without
    // allocating input matrices. Results are packed in primary shard order.
    const Word lanes = owned(main);
    for (auto *out : outputs) {
        require(out->length == width, "unequal output lengths");
        out->words.resize(lanes);
    }
    std::vector<Word> scratch;
    auto receive = [&](Word count) {
        scratch.resize(count);
        return scratch.data();
    };
    // Two zero padding words per local shard also represent the exterior.
    Word fragments = 0;
    for (const auto &f : main.parts) fragments += f.rank == world.rank;
    std::vector<std::vector<Word>> snapshots(arity);
    for (Word i = 0; i < arity; ++i) {
        auto &s = slices.at(first + i);
        if (s.right != read && !(access[i] & 1)) continue;
        if (access[i] & 2) {
            auto &local = snapshots[i];
            local.resize(lanes + fragments * 2, 0);
            Word pos = 0, cursor = 1;
            for (const auto &dest : main.parts) {
                Word offset = 0;
                const Word stop = pos + dest.length;
                for (const auto &src : s.parts) {
                    const Word lo = std::max(offset, pos - Word(pos && (access[i] & 4)));
                    const Word hi = std::min(offset + src.length, stop + Word(bool(access[i] & 8)));
                    if (src.rank == world.rank || dest.rank == world.rank) {
                        for (Word j = lo; j < hi; j += chunk) {
                            const int n = static_cast<int>(std::min(chunk, hi - j));
                            Word *buffer;
                            if (dest.rank == world.rank) {
                                buffer = local.data() + (cursor + j - pos);
                                if (src.rank == world.rank)
                                    std::copy_n(s.arena->base + (src.offset + j - offset), n, buffer);
                                else
                                    mpi(MPI_Recv(buffer, n, MPI_UINT64_T, src.rank, sliceTag,
                                                 MPI_COMM_WORLD, MPI_STATUS_IGNORE));
                            } else {
                                buffer = s.arena->base + (src.offset + j - offset);
                                mpi(MPI_Send(buffer, n, MPI_UINT64_T, dest.rank, sliceTag, MPI_COMM_WORLD));
                            }
                            if (s.right == read) {
                                trace.event("slice-input", step, s.id, src.rank, dest.rank, j, n);
                                trace.data(step, s.id, buffer, n);
                            }
                        }
                    }
                    offset += src.length;
                }
                if (dest.rank == world.rank) cursor += dest.length + 2;
                pos = stop;
            }
            continue;
        }
        auto &words = s.words;
        if (lanes) words.resize(s.length);
        Word base = 0;
        for (const auto &f : s.parts) {
            for (Word j = 0; j < f.length; j += chunk) {
                const Word count = std::min(chunk, f.length - j);
                Word *buffer = lanes ? words.data() + base + j : receive(count);
                if (f.rank == world.rank)
                    std::copy_n(s.arena->base + f.offset + j, count, buffer);
                if (world.size > 1)
                    mpi(MPI_Bcast(buffer, static_cast<int>(count), MPI_UINT64_T, f.rank, MPI_COMM_WORLD));
                trace.event("slice-input", step, s.id, f.rank, base + j, count);
                trace.data(step, s.id, buffer, count);
            }
            base += f.length;
        }
        inputs[i] = words.data();
    }
    std::vector<Word> result(2 + outputs.size());
    Word failed = width, base = 0, local = 0, cursor = 1;
    for (const auto &f : main.parts) {
        if (world.rank == f.rank) {
            for (Word i = base; i < base + f.length; ++i) {
                for (Word j = 0; j < arity; ++j)
                    if (access[j] & 2) inputs[j] = snapshots[j].data() + cursor;
                ++cursor;
                kernel(result.data(), lengths.data(), i, width, 0, inputs.data(), 0);
                if (result[0]) { failed = i; break; }
                for (size_t j = 0; j < outputs.size(); ++j)
                    outputs[j]->words[local] = result[j+2];
                ++local;
            }
            cursor += 2;
            if (failed != width) break;
        }
        base += f.length;
    }
    // The read loan protects the original data until wait. The temporary
    // replica is no longer needed after this rank's last lane.
    for (Word i = 0; i < arity; ++i) {
        auto &s = slices.at(first + i);
        if (s.right == read) std::vector<Word>().swap(s.words);
    }
    // No result enters an arena until every lane has succeeded. Select
    // the first failing logical index, including when some ranks are idle.
    Word failure = width;
    mpi(MPI_Allreduce(&failed, &failure, 1, MPI_UINT64_T, MPI_MIN, MPI_COMM_WORLD));
    if (failure != width) {
        rt.flow.rejected = true;
        if (failure == failed) {
            std::fprintf(stderr, "LLVOS kernel lane %" PRIu64 ": ", failure);
            if (result[0] <= arity)
                std::fprintf(stderr, "argument %" PRIu64 ": index %" PRIu64
                             " outside slice of length %" PRIu64 "\n",
                             result[0], result[1], lengths.at(result[0] - 1));
            else if (result[0] >= arity + 3) {
                const Word code = result[0] - arity - 3;
                const char *axis[] = {"length", "row", "column"};
                std::fprintf(stderr, "argument %" PRIu64 ": %s %" PRIu64 " %s slice shape\n",
                             code / 3 + 1, axis[code % 3], result[1],
                             code % 3 == 0 ? "incompatible with" : "outside");
            } else std::fprintf(stderr, "%s\n", result[0] == arity + 1 ?
                              "division by zero" : "kernel block visit limit exceeded");
        }
        return;
    }
    for (auto *out : outputs) {
        const bool redistribute = !std::equal(main.parts.begin(), main.parts.end(),
            out->parts.begin(), out->parts.end(), [](const Fragment &a, const Fragment &b) {
                return a.rank == b.rank && a.length == b.length;
            });
        // Walk the receiving partition once. A broadcast chunk may cross
        // multiple shard boundaries, including disjoint shards on this rank.
        std::vector<Word> packed;
        if (redistribute) packed.reserve(owned(*out));
        Word start = 0, sent = 0, offset = 0;
        auto dest = out->parts.begin();
        for (const auto &f : main.parts) {
            if (redistribute || f.rank == world.rank) {
                for (Word j = 0; j < f.length; j += chunk) {
                    const Word count = std::min(chunk, f.length - j);
                    Word *buffer = f.rank == world.rank ? out->words.data() + sent + j : receive(count);
                    if (redistribute && world.size > 1)
                        mpi(MPI_Bcast(buffer, static_cast<int>(count), MPI_UINT64_T, f.rank, MPI_COMM_WORLD));
                    trace.event("slice-output", step, out->id, f.rank, start + j, count);
                    trace.data(step, out->id, buffer, count);
                    if (!redistribute) continue;
                    for (Word k = 0; k < count;) {
                        require(dest != out->parts.end(), "incomplete output layout");
                        const Word n = std::min(count - k, dest->length - offset);
                        if (dest->rank == world.rank)
                            packed.insert(packed.end(), buffer + k, buffer + k + n);
                        k += n;
                        offset += n;
                        if (offset == dest->length) {
                            ++dest;
                            offset = 0;
                        }
                    }
                }
            }
            if (f.rank == world.rank) sent += f.length;
            start += f.length;
        }
        if (redistribute) out->words = std::move(packed);
        require(out->words.size() == owned(*out), "incomplete slice result");
    }
}

// Earlier waits in an additive epoch leave their snapshots and loans
// live. At the last wait, apply each output once in dynamic borrow order.
void Memory::reclaim(Word id, bool commit) {
    auto &s = slices.at(id);
    require(!s.returned && (commit || s.right == add), "invalid slice return");
    s.returned = true;
    trace.event("slice-wait", step, id, commit);
    if (!commit) {
        life.event("closed-window", step, id, 0);
        return;
    }
    std::vector<Word> group;
    if (s.right == add) {
        for (const auto &[other, x] : slices) {
            if (x.right != add || x.group != s.group) continue;
            require(x.returned && x.arena == s.arena && x.type == s.type,
                    "incomplete slice accumulation");
            group.push_back(other);
        }
    } else group.push_back(id);
    if (s.right != read) {
        for (Word key : group) {
            const auto &arg = slices.at(key);
            Word start = 0;
            for (const auto &f : arg.parts) {
                if (f.rank == world.rank) {
                    auto *dest = arg.arena->base + f.offset;
                    const auto *src = arg.words.data() + start;
                    if (arg.right == write) std::copy_n(src, f.length, dest);
                    else for (Word i = 0; i < f.length; ++i)
                        dest[i] = fieldOp(dest[i], src[i], arg.type, LLVOS_FIELD_ADD);
                    start += f.length;
                }
            }
        }
        sync(*s.arena);
        if (trace) for (Word key : group) {
            const auto &arg = slices.at(key);
            for (const auto &f : arg.parts) {
                if (f.rank != world.rank) continue;
                for (Word j = 0; j < f.length; j += chunk) {
                    const Word count = std::min(chunk, f.length - j);
                    trace.event("slice-stored", step, key, arg.arena->region, f.offset + j, count);
                    trace.data(step, key, arg.arena->base + f.offset + j, count);
                }
            }
        }
    }
    for (Word key : group) {
        slices.erase(key);
        life.event("unwindow", step, key);
    }
    life.event("closed-window", step, id, 1);
}

} // namespace llvos
