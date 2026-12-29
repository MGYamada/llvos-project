// Minimal host for the three-rank examples/hello.llo projection of rank 1.
// No other callbacks may be used by this program.
#include <stdint.h>
#include <stdlib.h>
typedef uint64_t W;
typedef W (*Worker)(W);
typedef void (*Spawn)(W *, W, W, Worker, const W *, W, W, W, W);
typedef void (*Wait)(W *, W, W, W, W, W);
extern void llvos_entry(W *, Spawn, Wait, void *, void *, void *, void *, void *, void *, void *, void *);

static void launch(W *state, W step, W id, Worker f, const W *pids, W n, W kind, W value, W cost) {
    if (step || *state || id || n != 1 || pids[0] != 1 || value != 1 || kind || cost) abort();
    *state = f(value);
}

static void join(W *state, W step, W id, W expected, W local, W flags) {
    if (*state != 1 || step != 1 || id || expected != 3 || local != 1 || flags) abort();
    *state = 2;
}

int main(void) {
    W state = 0;
    llvos_entry(&state, launch, join, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL);
    return state != 2;
}
