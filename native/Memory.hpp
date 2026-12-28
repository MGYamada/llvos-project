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
        bool mapped = false;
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
    std::map<Word, Task> tasks;
    std::map<Word, const Arena *> stencilReads;

    void allocate(Word id, bool shared, Word count);
    void launch(Word id, const Word *data, RangeWorker range, Word cost);
    void stencil(Word id, const Word *data, EdgeWorker worker, RangeWorker range,
                 Word cost, Word reads, bool halo, Word uniform);
    void await(Word id);
    void borrow(Word id, const Word *data);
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
    bool empty() const { return arenas.empty() && windows.empty() && tasks.empty() && stencilReads.empty(); }
    size_t taskCount() const { return tasks.size(); }
    size_t windowCount() const { return windows.size(); }
    size_t arenaCount() const { return arenas.size(); }
};

} // namespace llvos
