#pragma once

#include "Runtime.hpp"
#include <optional>

namespace llvos {

class Memory {
    struct Arena {
        Word region = 0;
        std::vector<Word> storage;
        Word *base = nullptr;
        Word size = 0;
        MPI_Win shared = MPI_WIN_NULL;
    };
    struct Fragment {
        int rank;
        Word offset, length, route;
    };
    struct Contributions {
        // Per-rank packing order, with each position measured in the
        // logical PID order of ONE window.add instruction.
        std::map<int, std::vector<size_t>> positions;
        std::vector<Word> local;
        Word type = 0;
        size_t width = 0;
        size_t issues = 0;
    };
    struct Window {
        Word id = 0;
        Word region = 0;
        Arena *arena = nullptr;
        Word user = 0;
        int borrower = 0;
        Word right = 0;
        Word group = 0;
        std::vector<int> participants;
        bool returned = false;
        std::vector<Fragment> parts;
        std::map<int, Word> exposed;
        MPI_Win rma = MPI_WIN_NULL;
        Word delta = 0;
        std::optional<Contributions> ordered;
        bool mapped = false;
    };
    struct SliceArgument {
        Word base;
        Word id, right, group, type, length;
        Arena *arena;
        std::vector<Fragment> parts;
        // During dispatch reads are dense on computing ranks only. At
        // wait each rank holds only the words for its own output shards.
        std::vector<Word> words;
        bool returned = false;
    };
    struct Task {
        std::future<Word> done;
        Arena *arena;
        Word expected;
    };

    Runtime &rt;
    const World &world;
    const RankTrace &trace;
    const RankTrace &life;
    Word step = 0;
    std::map<Word, Arena> arenas;
    std::map<Word, Window> windows;
    std::map<Word, SliceArgument> slices;
    std::map<Word, Task> tasks;
    std::map<Word, const Arena *> stencilReads;

    void allocate(Word id, bool shared, Word count);
    void launch(Word id, const Word *data, RangeWorker range, Word cost);
    void stencil(Word id, const Word *data, EdgeWorker worker, RangeWorker range,
                 Word cost, Word reads, bool halo, Word uniform);
    void await(Word id);
    void lend(Word id, const Word *data);
    void dispatch(Word first, Word arity, Word count, const Word *access, RangeWorker kernel);
    void reclaim(Word id, bool commit);
    void borrow(Word id, const Word *data, Word length);
    Word transfer(Window &window, Word value, Word type = 0);
    void accumulate(Window &w);
    void close(Word id, bool commit);
    void release(Word id);
    void sync(const Arena &arena, std::optional<Word> resource = std::nullopt);
    void message(const Window &w, const Fragment &f, Word offset, Word *buffer,
                 int count, int from, int to, int tag);
    Word *mapped(Window &window, const Fragment &part);
public:
    explicit Memory(Runtime &runtime)
        : rt(runtime), world(runtime.world), trace(world.windowTrace), life(world.lifetimeTrace) {}
    void discard();
    static void clipRead(std::vector<Word> &words, const Control::ReadRange &range);
    void execute(Word index, const Word *data, Word length, EdgeWorker worker, RangeWorker range);
    bool empty() const { return arenas.empty() && windows.empty() && slices.empty() &&
                               tasks.empty() && stencilReads.empty(); }
    size_t taskCount() const { return tasks.size(); }
    size_t windowCount() const { return windows.size() + slices.size(); }
    size_t arenaCount() const { return arenas.size(); }
};

} // namespace llvos
