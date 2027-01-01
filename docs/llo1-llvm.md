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

Each `define llo` entry declares `system N`, `system %size` (MPI size), or
`system %P` for one of its own `i64` parameters. The count must be in
1 through 2³¹−1. Use `--entry=NAME` to select one of several entries at
compile time. Bind scalar arguments with `--llvos-arg=P=8` at execution.
Use `--link-llvm=FILE.ll` or `--link-llvm=FILE.bc` to supply ordinary
calculation functions within the checked scalar subset. Neither a generated
LLVM module nor a library can serve as a distributed source.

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
once. An empty external array needs zero parts. Array elements use their
declared width in memory and on the wire. Integer results print as unsigned
bit patterns in decimal. Floating results print as `f0x` followed by 8 or
16 hexadecimal digits, preserving NaN payloads and signed zero.

An MPI application can call [llvos_run_image](../native/include/llvos/llo1.h)
on its communicator. The [C test client](../tests/llo1_api.c) uses multiple
buffers, including a rank with no data. Any overlapping local buffers that
involve a writable part are rejected before the entry starts. The caller
retains ownership and receives committed updates in the original buffers.

## Ownership and execution

- `alloc T n [init v]` creates an internal array of positive length. The
  length must be computable from startup values. The initial value defaults
  to zero. A dynamic length violation fails when the instruction runs.
- `%l, %r = split %x at k` consumes the parent. The cut must lie strictly
  inside the slice. `%x2 = merge %l, %r` consumes adjacent pieces of the
  same root in ascending order. Release each whole internal allocation
  exactly once. External arrays may remain split on return.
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
