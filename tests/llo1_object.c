/* Exercise the installed rank ABI independently of the C++ runtime.
 * The callbacks model just the operations used by llo1-step.llo. */
#include <llvos/LLO1ABI.h>
#include <assert.h>
#include <stdint.h>

typedef uint64_t word;
typedef uint32_t (*kernel_fn)(word, const word *, const unsigned char *const *, word *, word *);
extern uint32_t LLVOS_ENTRY_SYMBOL(void *, word *, void **);

static int context, region, ticket;
static word staged, published;

static void visit(void *ctx, word block) {
    assert(ctx == &context && block == 0);
    context++;
}

static void *allocate(word processes, word rank, word size, word n, word init, word type, void *ctx) {
    assert(ctx == &context && processes == 2 && rank == 1 && size == 3);
    assert(n == 4 && init == 0 && type == 64);
    return &region;
}

static void *launch(void *ctx, kernel_fn kernel, word id, word count, void *const *handles,
                    word *args, const word *modes, const unsigned char *reads) {
    assert(ctx == &context && id == 0 && count == 1 && handles[0] == &region);
    assert(modes[0] == LLVOS_ACCESS_MUT);
    const unsigned char *views[1] = {0};
    args[0] = 4;
    word budget = 1;
#ifdef TEST_INDEX_READ
    /* A full-snapshot callback can pass the entry's args through unchanged.
     * A local callback may instead supply only the chunk for lane 3. */
    word data[] = {10, 20, 30, 3};
    assert(reads[0] == LLVOS_READ_INDEX && args[count] == 0);
    views[0] = (const unsigned char *)data;
    assert(kernel(3, args, views, &staged, &budget) == 0 && budget == 0 && staged == 4);
    budget = 1;
    views[0] = (const unsigned char *)(data + 3);
    args[count] = 3;
#else
    assert(reads[0] == LLVOS_READ_UNUSED);
#endif
    assert(kernel(3, args, views, &staged, &budget) == 0 && budget == 0 && staged == 4);
    assert(kernel(3, args, views, &staged, &budget) == LLVOS_FAULT_LIMIT);
    return &ticket;
}

static void wait_ticket(void *ctx, void *handle) {
    assert(ctx == &context && handle == &ticket && published == 0);
    published = staged;
}

static word load(void *ctx, void *handle, word i) {
    assert(ctx == &context && handle == &region && i == 3);
    return published;
}

static void release(void *ctx, void *handle) {
    assert(ctx == &context && handle == &region);
    region++;
}

static uint32_t status(void *ctx) {
    assert(ctx == &context);
    return 0;
}

int main(void) {
    void *ops[LLVOS_CALLBACK_COUNT] = {
        [LLVOS_OP_ALLOC] = (void *)allocate, [LLVOS_OP_LAUNCH] = (void *)launch,
        [LLVOS_OP_WAIT] = (void *)wait_ticket, [LLVOS_OP_LOAD] = (void *)load,
        [LLVOS_OP_RELEASE] = (void *)release, [LLVOS_OP_STATUS] = (void *)status,
        [LLVOS_OP_VISIT] = (void *)visit
    };
    word out = 0;
    assert(LLVOS_ENTRY_SYMBOL(&context, &out, ops) == 0);
    assert(context == 1 && region == 1 && out == 4);
    return 0;
}
