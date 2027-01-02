# LLO 1 on LLVM and MPI

A distributed program is a `.llo` source file beginning with `llo 1`.
Lean checks its scalar SSA, control flow, calls and linear resources. The
checked program produces standard LLVM IR for inspection. At launch, Lean
rechecks the saved Image, specializes the computation for each rank and
lowers distributed operations to runtime calls. LLVM verifies the generated
IR before and after optimization. ORC LLJIT compiles the CPU code.

## First run

Build the native tools with LLVM 23.1.7 and MPI 5.0 as described in the
[README](../README.md). Use the same MPI installation for `mpiexec`.

```sh
cmake --build build/native --parallel 4
export PATH="$PWD/build/native/bin:$PATH"
llvos --check examples/llo1-step.llo
llvos --run-ref examples/llo1-step.llo 3
mpiexec -n 3 llvos-lli examples/llo1-step.llo
mpiexec -n 3 llvos-lli --llvos-broadcast examples/llo1-step.llo
llvos --emit-llo-ir examples/llo1-step.llo
llvos --emit-llvm examples/llo1-step.llo 3 2
llvos --emit-image examples/llo1-step.llo -o build/step.image
llvos --check-image build/step.image
mpiexec -n 1 llvos-image build/step.image -O0
LLVOS_PLACEMENT=2,0 mpiexec -n 3 llvos-image build/step.image -O2
ctest --test-dir build/native -R '^llo1' --output-on-failure
```

The [step kernel](../examples/llo1-step.llo) returns the values 1 through 4
into a four-element slice. The entry reads its last element, so each run
prints `4` once. `system 2` fixes the logical process count at two. Placement
`2,0` assigns those processes to ranks 2 and 0. Rank 1 participates in
collectives even though it owns no elements. The default mapping is cyclic.
Supply one comma-separated rank per logical PID, starting at PID 0.
Several PIDs may share a rank. Each rank must be in the MPI world.

Each `define llo` entry declares `system N`, `system %size` (MPI size), or
`system %P` for one of its own `i64` parameters. The count must be in
1 through 2³¹−1. Use `--entry=NAME` to select one of several entries at
compile time. Bind scalar arguments with `--llvos-arg=P=8` at execution.
Keep the option and binding together as one word. Linked executables
reject extra file names and unknown options. Ordinary LLVM programs run
by `llvos-lli` receive the words after their input file unchanged.
Use `--link-llvm=FILE.ll` or `--link-llvm=FILE.bc` to supply ordinary
calculation functions within the checked scalar subset. Neither a generated
LLVM module nor a library can serve as a distributed source.

## Direct launch and LLVM helpers

On a shared filesystem `llvos-lli` can read a `.llo` file on each rank.
For explicit control, put `--llvos-per-rank` or `--llvos-broadcast` before
the source. The latter makes rank zero read the source and all libraries,
then distribute the selected Image. It also accepts `-` for standard
input. All ranks must agree on the input mode, entry and number of
libraries. A missing file on any required reader vetoes the launch.
In automatic mode the startup timeout defaults to five seconds. Set
`LLVOS_MPI_START_TIMEOUT_SECONDS` to a positive integer to change it.

For example, supply a scalar function in an ordinary LLVM module.

```sh
cat > build/inc.ll <<'EOF'
define i64 @inc(i64 %x) {
  %next = add i64 %x, 1
  ret i64 %next
}
EOF
sed 's/add i64 %index, 1/call i64 @inc(i64 %index)/' examples/llo1-step.llo > build/call.llo
llvos-as build/inc.ll -o build/inc.bc
llvos --check build/call.llo --link-llvm=build/inc.ll
llvos-link build/call.llo build/inc.bc -o build/call.image
mpiexec -n 3 llvos-image build/call.image
mpiexec -n 3 llvos-lli --llvos-broadcast build/call.llo --link-llvm=build/inc.ll
```

Both launches print `4`. LLVM parses and verifies the libraries before
linking and verifies the linked module. Lean checks the reachable
computation. Helpers use direct calls and the default calling convention.
Use external linkage for visible functions. Internal and private helpers
can be called inside their library. Private functions receive stable
names in order of first use from the selected entry. The LLVM linker
resolves weak and link-once definitions. Two strong definitions of the
same symbol or inconsistent function signatures fail with both file names.
Use equivalent definitions when relying on a mergeable symbol. If its
resolution is unchanged, reordering libraries or adding an unused library
preserves the Image and Trace identity, even when several private functions
have the same name. Unused globals may accompany a library. References to
global data, constructors, reserved LLVOS names and attributes, inline
assembly and indirect calls are rejected.

### C helpers with loops

Use the matching Clang to retain scalar operations and control flow.
For example, this loop counts the steps from 3 to 1.

```sh
cat > build/count.c <<'EOF'
unsigned long collatz(unsigned long n) {
    unsigned long steps = 0;
    while (n > 1) {
        n = (n & 1) ? 3 * n + 1 : n >> 1;
        steps++;
    }
    return steps;
}
EOF
clang -O0 -fwrapv -S -emit-llvm build/count.c -o build/count.ll
sed 's/add i64 %index, 1/call i64 @collatz(i64 %index)/' examples/llo1-step.llo > build/count.llo
llvos --run-ref build/count.llo 3 --link-llvm=build/count.ll
mpiexec -n 3 llvos-lli build/count.llo --link-llvm=build/count.ll -O2
```

Both runs print `7`. The importer promotes non-escaping scalar locals to
SSA. It drops recognized compilation hints, including Clang's numeric
`min-legal-vector-width`, before checking the scalar instructions. A
remaining memory operation or unsupported attribute prevents import.
Optimizing the C source first can introduce `exact`, `nsw` or `nuw`. These
flags can produce poison and are outside LLO 1. Apply optimization after
LLVOS checking and lowering. The [helper tests](../tests/llo1_helpers.py)
also show how to call multi-argument functions.

### Generate values without an input slice

The [scale kernel](../examples/llo1-scale.llo) uses `%index` inside its
body. The entry passes the output and a uniform factor with
`launch @scale(%out, 0.125)`. The kernel computes `0.125 * sqrt(index)`
and uses `select` to suppress results below 0.25. Use `float` and `double`
as the operand and result types. The suffixes `.f32` and `.f64` belong
to intrinsic names such as `@llvm.sqrt.f64`.
See [checked LLVM intrinsics](llo1-intrinsics.md) for all supported
overloads, pair results, immediate arguments and error handling.

```sh
mpiexec -n 3 llvos-lli examples/llo1-scale.llo '--llvos-arg=out=[0,0,0,0,0]' --dump-arrays
```

This prints four zeros and 0.25, each in hexadecimal floating-point bits.

## Inspect a program

```sh
llvos --inspect examples/llo1-step.llo --json
llvos --inspect build/step.image 3 2 --jit-dump build/step-rank2 --json
llvos --emit-object examples/llo1-step.llo 3 2 \
  --target aarch64-unknown-linux-gnu -o build/step.o
```

The first command reports the entry, kernels, functions and four version
numbers. For each kernel parameter, `snapshot` indicates whether any
block loads its old value, even if only some lanes execute that block.
`indexOnly` is true if the kernel reads that parameter and every load
uses `%index` directly. The runtime checks the actual layout at each
launch. Adding a size and a rank resolves the process count and entry
symbol. Supply a new directory for `--jit-dump`. It contains the checked
logical module (`source.ll`), the lowered module (`rank.ll`) and its
verified optimization with `opt` (`rank-O2.ll`). The installed
`LLVOSPass.so` also provides `llvos-kernels` to optimize only marked
computation functions in lowered IR.

The object command emits position-independent code and a `.json` manifest
with the callback order, target and ABI. It also supports
`x86_64-unknown-linux-gnu` and `arm64-apple-macosx`. A rank object needs
matching runtime callbacks. Use an Image or an embedded executable to
launch a complete program.

An update removes the previous manifest from view first and publishes the
new manifest last. A failed rename restores the old pair. If restoration
itself fails, the diagnostic identifies the directory with recovery files.
Use one writer per path and treat a missing manifest as incomplete output.

The generated header defines the launch callback's per-argument read
hints. `LLVOS_READ_UNUSED` needs no data. A callback can supply a complete
view for any nonzero hint by passing the entry's `args` buffer through
to the kernel with the slice lengths in `args[i]`. For `LLVOS_READ_INDEX`
the entry also initializes `args[argc + i]` to zero. A callback that
supplies a local chunk puts its first slice-relative index there and
sets `views[i]` to the first element of that chunk. Only the index hint
provides this extra slot. The length in `args[i]` always covers the
entire slice.

## External arrays

The [reverse example](../examples/llo1-reverse.llo) reads the old value
at the opposite end of its mutable slice. Lanes can read any position
inside the borrowed slice, including values another lane will replace.
All reads of that slice observe its contents at launch.

```sh
llvos --emit-image examples/llo1-reverse.llo -o build/reverse.image
llvos --run-ref examples/llo1-reverse.llo 3 '--llvos-arg=data=[1,2,3,4]' --dump-arrays
mpiexec -n 3 llvos-image build/reverse.image '--llvos-arg=data=[1,2,3,4]' --dump-arrays
mpiexec -n 1 llvos-image build/reverse.image --llvos-arg=data=4 '--llvos-part=data=0:[1,2]' --dump-arrays \
  : -n 1 llvos-image build/reverse.image --llvos-arg=data=4 '--llvos-part=data=2:[3,4]' \
  : -n 1 llvos-image build/reverse.image --llvos-arg=data=4
```

Each invocation prints `data=[4,3,2,1]`. A whole-array argument uses rank 0
as the caller. For distributed buffers, pass the global length on every rank
and zero or more local parts. Each part specifies its global starting index
and its contiguous values. Their union must cover the entire array exactly
once. An empty external array needs zero parts. The MPI runtime streams
the caller's intervals in logical order using at most 64 KiB of transfer
space per rank. It computes Trace digests during transfer. Only
`--dump-arrays` allocates a complete display buffer on rank zero.
Kernel snapshots are described below. Array elements use their declared
width in memory and on the wire. Integer results print as unsigned
bit patterns in decimal. Floating results print as `f0x` followed by 8 or
16 hexadecimal digits, preserving NaN payloads and signed zero.

An MPI application can call [llvos_run_image](../native/include/llvos/llo1.h)
on its communicator. The [C test client](../tests/llo1_api.c) uses multiple
buffers, including a rank with no data. Compile against the installed
`llvos/llo1.h` and its generated `LLO1ABI.h`. The header selects a linker
symbol that includes the generation and Runtime version. Any overlapping local buffers that
involve a writable part are rejected before the entry starts. The caller
retains ownership and receives committed updates in the original buffers.

## Ownership and execution

- `alloc T n [init v]` creates an internal array of positive length. The
  length must be computable from startup values. The initial value defaults
  to zero. A dynamic length violation fails when the instruction runs.
  If the runtime cannot allocate a chunk, it reports the first failing
  MPI rank, the zero-based region ID, the total bytes and the requested
  chunk size. Reduce the length or distribute ownership across more ranks.
  The old `LLVOS_ARENA_LIMIT_BYTES` and `LLVOS_HOST_LIMIT_BYTES` controls
  belonged to the retired runtime and have no effect in LLO 1. Account for
  staging and input snapshots when sizing the job.
- `%l, %r = split %x at k` consumes the parent. The cut must lie strictly
  inside the slice. `%x2 = merge %l, %r` consumes adjacent pieces of the
  same root in ascending order. Release each whole internal allocation
  exactly once. External arrays may remain split on return.
  The [history example](../examples/llo1-history.llo) splits at a uniform
  loop index, updates a single cell, then merges the pieces for the next
  iteration. With `'--llvos-arg=data=[0,0,0,0,0]'` and `--dump-arrays` it
  prints `data=[1,2,3,4,5]`. A bad split reports the offset and length.
  Direct source execution also gives the source line. A saved Image uses
  the block and split number because it carries no source locations.
- A kernel declares each parameter as a scalar, a shared `&[T]` input, an
  exclusive `&mut [T]` output or a `&reduce(op) [T]` contribution. The
  kernel returns one scalar per output in declaration order. Output lengths
  must agree. `%index` is relative to the output slice. `%x.len` is the
  length of a formal slice.
- `launch` takes all loans together and returns one ticket, even for empty
  outputs. The CPU currently evaluates the lanes synchronously and stages
  their results. `wait` consumes a ticket once. A failure becomes observable
  at its own wait. Earlier successful updates survive. Run the
  [wait example](../examples/llo1-wait.llo) with `'--llvos-arg=a=[8]'`,
  `'--llvos-arg=b=[1]'` and `--llvos-arg=first=1` or `0`. Both runs fail at
  the bad read. With `--dump-arrays` the first shows `a=[16]` and the second
  shows `a=[8]`.
- `phi region` and `phi ticket` move handles simultaneously on the selected
  incoming edge. The checker compares slice intervals and outstanding loans
  at each join. Only unborrowed whole private arrays of matching length
  and element type can exchange roles. The [loop example](../examples/llo1-carry.llo)
  carries a third array's pending update across the swap. With
  `--llvos-arg=n=3` it returns `3 8`.

The language generation and Runtime, Image and Trace versions are defined
in [Lean](../LLVOS/ABI.lean). All four start at 1. The generated header
also identifies scalar types, borrow modes, runtime callbacks and faults.

During specialization, entry blocks longer than 256 actions are split
into internal LLVM functions of at most 256 actions each. A launch counts
as one action. The entry keeps the original branches, joins and Trace
events. Each call checks its status before using any results or starting
the next part, including when a kernel reports a failure at `wait`.

## Scalar computation and limits

The scalar subset uses LLVM integer types from `i1` through `i64`, `float`
and `double`. Arrays support `i8`, `i16`, `i32`, `i64`, `float` and `double`.
A register refers to the same type on every use. The checker verifies SSA
dominance, including incoming values on each edge of a `phi`. Each function
has a single return signature. Calls between scalar helpers must be acyclic.

- Integer addition, subtraction and multiplication wrap at the declared
  width. Shifts require an amount below the width. `udiv`, `urem`, `sdiv`
  and `srem` reject division by zero. Both signed operations reject the
  minimum signed integer paired with −1.
- Use `trunc`, `sext` and `zext` for width changes. `sitofp` and `uitofp`
  round directly to the destination type. See the [quotient, remainder
  and conversion example](../examples/llo1-parts.llo).
- Floating arithmetic and precision conversions canonicalize
  NaNs. Copies, branches, argument passing, `phi` and `select` preserve
  every bit. Arithmetic uses the natural precision of each operation.
  The JIT tracks whether a floating result came from arithmetic or a
  copy, including across helper calls and loop edges. It normalizes
  computed NaNs when a kernel returns, a helper returns to the entry
  or an intrinsic can observe the original bits. Plain arithmetic loops
  can still defer normalization until the result is visible.
- Each kernel output position gets 1,000,000 basic block entries by default.
  Override this for a run with `--kernel-limit=N`. This counts the initial
  block, repeated entries and blocks entered by callees before LLVM
  optimization. A return in block N succeeds. Entering N+1 fails at
  the corresponding `wait`. Generated checks do not consume the budget.
  The same kernel limit applies to `--run-ref` and MPI. The reference
  interpreter has a separate fixed entry limit of 2⁶⁴−1 basic block
  visits. MPI does not apply that entry limit.

## Reductions and dynamic reads

[The reduction example](../examples/llo1-reduce.llo) contributes 3 and 4
to a sum and a product. Both start at 2. Run it with `'--llvos-arg=sum=[2]'`,
`'--llvos-arg=product=[2]'` and `--dump-arrays` to obtain 9 and 24.

A reduction borrow only contributes values. A group starts from the current
value of each element once. Compatible contributions fold in dynamic launch
order and in formal parameter order within each launch. The last successful
wait on a slice publishes its group. Disjoint slices commit independently.
Integer extrema use `smax`, `smin`, `umax` or `umin`. Floating `min` and
`max` propagate canonical NaNs and choose −0 and +0 respectively when
the operands are zeros with opposite signs.

[The gather example](../examples/llo1-gather.llo) reads `%indices` at
`%index` and uses the result to look up `%src`. The CPU runner makes a
separate transfer decision for each argument before running any lanes.
When an `indexOnly` slice and the first output have the same allocation
length, slice start and slice length, their chunks match. The kernel
reads those committed values locally, with no input broadcast or copy.
This also works for `&mut` because writes remain staged until `wait`.

An indirect or computed index anywhere in the kernel, or a different
layout, requires a full snapshot of that input. Those broadcasts occur
before lane execution, so individual lanes can still skip loads. A
short input fails only if a lane actually reads past its end. Aligned
outputs use local staging. Outputs with different partitions are
redistributed before any of them can be published.

For length `n` and process count `p`, each process owns `n / p` elements
and the first `n % p` processes own one extra. The [Lean transfer
model](../LLVOS/LLO1/Transfer.lean) proves that the read flags cover
exactly the kernel loads, that every index-only load uses the lane index,
and that the local offset addresses the same global element inside the
chunk. Each element of a valid slice has a unique source process. The
model assumes an agreed placement.

## Distribution and replay

An Image stores the selected entry and its reachable code. It has no
rank assignment or machine code. An executable contains the same Image
bytes and starts the same runtime as `llvos-image`. To link directly from
source, run `llvos examples/llo1-reverse.llo -o build/reverse`.

```sh
llvos --embed-image build/reverse.image -o build/reverse
mpiexec -n 3 llvos-image build/reverse.image '--llvos-arg=data=[1,2,3,4]' \
  --trace=build/reverse.json --dump-arrays
mpiexec -n 3 build/reverse '--llvos-arg=data=[1,2,3,4]' \
  --replay=build/reverse.json --dump-arrays
```

Use a new output path for each recording. A Trace stores the selected
program's identity, MPI size, effective placement, execution limit, scalar
arguments and a SHA-256 digest of each initial array. The digest covers
all elements in ascending logical index order, using little-endian bytes
at the declared width. It includes unread elements, signed zeros and NaN
payloads. Supply the original inputs for replay. Their physical partition
may change. Replay restores the recorded placement unless one is supplied
and checks the inputs before running the entry. It then compares control
flow, launches, waits, commits, failures, results and final array digests.

Image loading requires an exact match for the generation and Image version.
Trace replay checks the generation and Trace version. The Runtime and Image
versions in a Trace identify the producer. A breaking language change
increments the generation. Incompatible changes to a runtime call, Image
encoding or Trace format increment only the affected version. A compatible
extension leaves these numbers unchanged.

For repeated runs, set `LLVOS_JIT_CACHE` to an absolute path to a private
directory owned by the current user. Treat cached objects as executable
code. Interrupted writes may leave `*.llvos-obj.tmp.*` files. Remove those
files only while no jobs are using the cache. A later write uses a fresh
name and leaves other writers' temporary files alone.
`LLVOS_TIMING=1` reports per-rank input, MPI startup, admission,
specialization, binding, JIT, cache and execution times on standard error.
Some phases overlap. See the [benchmark guide](ci.md#toolchain-measurements).
The key includes the checked computation, specialization, target, runtime
entry, code generator and optimization level. Each rank rechecks its Image
and generated IR before using a cached object.
