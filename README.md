# LLVOS

LLVOS is an experimental Lean, LLVM and MPI runtime for distributed memory.
The long-term goal is to pool the memory of many GPUs. **v0.1.4 runs on
CPUs.** All v0.1.x development and qualification stay on CPUs. The
[offline device tools](docs/device-codegen.md) can generate and check
PTX and CUDA Tile IR without discovering or initializing a GPU. Real A100
execution is a [v0.2.0 release gate](https://github.com/MGYamada/llvos-project/issues/42).
For the new LLVM-based LLO 1 frontend, see the [CPU and MPI guide in
Japanese](docs/llo1-llvm.ja.md) and the [first example](examples/llo1-step.llo).
This implementation starts with straight-line `i64` kernels. The remaining
v0.1.x commands are described in the [existing language guide](docs/llo.md).

[![Open in Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/MGYamada/llvos-project/blob/main/notebooks/ptx-smoke-test.ipynb)
For v0.2.0 development, try the [standalone PTX smoke test](docs/device-codegen.md#v020-colab-smoke-test)
on one NVIDIA GPU with compute capability 8.0 or higher.

A program owns logical regions and lends ranges to tasks and windows.
FinSystem places the logical processes and shards on the MPI ranks available
at launch.

The [v0.1.4 release notes](docs/v0.1.4-release-notes.md) show how to
solve a linear system with distributed slices, ordered floating-point
updates and parameters chosen at launch. Try the
[command-line tools](#run-distributed-programs-with-llvos) or explore
[runtime control](docs/control.md), [rank protocols](docs/control.md#rank-protocols)
and [floating-point stencils](examples/jacobi-converge.llo).
The examples include [separate neighbors](examples/ssh.llo),
[in-place updates](examples/leapfrog.llo), [block reads](examples/window-blocks.llo),
[region convergence](examples/region-converge.llo),
[a size chosen at launch](examples/profile.llo) and
[independent extents with typed controls](examples/parameters.llo).
Try [gradient descent](examples/gradient-descent.llo) for a shared
`f64` coefficient and ordered gradient accumulation. [Matrix multiplication](examples/matmul.llo)
and [tensor contraction](examples/tensor-contract.llo) use
[slice kernels](docs/slice-kernels.md) with a separate borrow mode per argument.
The [Richardson solver](examples/richardson.llo) combines all three features.

**Rebuild the compiler and runtime together and relink distributed
programs.** The native adapter changed from ABI 8 in
[v0.1.3](docs/v0.1.3-release-notes.md) to ABI 12. Saved images use
ABI 9 for fixed programs, ABI 10 for one `i64` argument, and ABI 11 for
other typed parameter lists. The reader also rechecks ABI 8 bitcode.
Use the exact Git revision when comparing test results.

Plain LLVM IR can use either `.ll` or `.llo`. LLVOS checks it with LLVM
23.1.7 and can link a host executable using the module's own `@main`.
The [LLVM-compatible tools](docs/toolchain.md) also accept distributed
source and single-module bitcode. Run a job directly with `llvos-lli` or build
an executable from the same `.bc`.
Use [`llvos-link`](docs/toolchain.md#linking-separate-workers) to combine
one `@boot` source with LLVM worker libraries. Choose
[kernel passes](docs/toolchain.md#choosing-optimizer-passes) and optionally
[cache rank objects](docs/toolchain.md#reusing-orc-objects).
The [SDK](docs/sdk.md) includes C and C++ checkers, an editor server
and two passes for stock `opt`.

With a `define llo @boot` entry, LLVOS builds a distributed executable. Its
launcher reads the world size and rank from MPI, calls the embedded Lean
specializer and JITs one local module with LLVM ORC. Compute nodes need
compatible MPI and system libraries, plus LLVM for shared builds.
They do not need the Lean compiler,
the source file or a directory of generated modules.

The [LLVM compatibility roadmap (in Japanese)](docs/llvm-compatibility-design.ja.md)
describes the current limits, proposed changes and acceptance tests.

Start with the [v0.1.0 design](docs/v0.1.0.md), the
[release review](docs/v0.1.0-release-review.md), the
[clean build and CI guide](docs/ci.md), the
[implemented LLO language](docs/llo.md), the
[ownership preservation proof](docs/ownership.md), the
[checked communication protocol](docs/protocol.md), the
[exchange and reduction trace guide](docs/protocol-traces.md), the
[MPI lifetime guide](docs/lifetime-traces.md), the
[two-host verification guide](docs/multihost.md), the
[window protocol and owner proofs](docs/window-protocol.md) and the
[distributed GPU memory goal](docs/distributed-gpu-memory.md).

## Try the Lean implementation

With [elan](https://github.com/leanprover/elan) installed, the repository
selects Lean 4.36.0. The root project has no external Lean packages.

```sh
lake build
lake test
export PATH="$PWD/.lake/build/bin:$PATH"
llvos --version
llvos --check examples/memory.llo
llvos --run-ref examples/memory.llo 2
llvos --run-ref examples/floating.llo 3
llvos --run-ref examples/jacobi-f64.llo 3
llvos --run-ref examples/feedback.llo 4
llvos --run-ref examples/gradient-descent.llo 4
llvos --run-ref examples/matmul.llo 4
llvos --run-ref examples/tensor-contract.llo 4
llvos --run-ref examples/richardson.llo 4 --llvos-arg=rate=0.25 --llvos-arg=tol=1e-6
LLVOS_PLACEMENT=3,0,2,3,0 llvos --run-ref examples/decision.llo 4
llvos --emit-protocol examples/protocol.llo 2 0
llvos --emit-windows examples/epochs.llo 3 1
llvos --emit-llvm examples/memory.llo 2 1
```

The [memory example](examples/memory.llo) fills two disjoint slices, borrows
one while the other task remains outstanding, reads across their boundary and
commits two contributions at the owners. The three sums are 8, 14 and 72.
Try `llvos --check tests/invalid/window-before-wait.llo` to see why waiting
for the other task cannot release the requested slice. Append `--json`
for [diagnostic codes, source lines and repair suggestions](docs/diagnostics.md).

The [ownership example](examples/ownership.llo) merges adjacent ranges
from two different splits while a disjoint writer is still outstanding.
Two identical readers and two independent additive epochs exercise the
[source and numeric invariants](docs/ownership.md). Its sums are 20 and 82.

The [mixed-precision dot product](examples/floating.llo) multiplies two
`f32` fields and sums the widened products in `f64`. It prints
`f0x4044000000000000` (40) and, after shifting the second field,
`f0x4041000000000000` (34). The [floating-point rules](docs/llo.md#floating-point-values)
fix rounding, NaN handling and the reduction order by logical PID.

The gradient example approaches the mean of `[0, 1, 2, 3, 4]`. Each
iteration uses a floating additive window, then broadcasts the gradient
with `window.sum f64 %r on all`. Even a rank with no logical processes
can compute its next coefficient and make the same stopping decision.
The matrix and tensor examples print checksums of 163 and (172, 198).

For a grid example, [field-add.llo](examples/field-add.llo) propagates a
center pulse with four shifts and three pointwise additions per step.
[shards.llo](examples/shards.llo) reads and writes each PID's own shard.
[jacobi.llo](examples/jacobi.llo) updates a complete array in one worker
launch, exchanging one word in each direction across each remote boundary.

## Use LLVM input and runtime control

Use the same compiler to verify an LLVM library, link a host entry point
or reuse an [integer worker generated by Clang](docs/control.md#clang-generated-integer-workers)
or a [floating worker](examples/sqrt-loop.llo).
The following commands only need the Lake
build, LLVM 23.1.7 tools and the system C linker driver.

```sh
export LLVM_CONFIG="$(command -v llvm-config)"
echo 'define i32 @main() { ret i32 0 }' > hello.ll
llvos --check hello.ll
llvos hello.ll -o hello
./hello
llvos --run-ref examples/llvm-worker.llo 3
llvos --run-ref examples/sqrt-loop.llo 3
```

[control.llo](examples/control.llo) chooses which task writes a region and
uses one `phi ticket` and one `wait` for both alternatives.
[feedback.llo](examples/feedback.llo) passes a reduction result to the
next iteration. In [decision.llo](examples/decision.llo), rank 3 decides
whether to continue. Each receiver explicitly consumes its right with
`receive`. The compiler supplies the acknowledgements and synchronization.
[subgroup.llo](examples/subgroup.llo) limits that exchange to two ranks.
See [the control guide](docs/control.md) for their launch and replay commands.

## Build the native compiler and runtime

Use CMake 3.24 or later, C++17, LLVM 23.1.7 with
`llvm-config`, `llvm-as`, `llvm-dis`, `opt`, `lli` and `llc`, and an implementation
of **MPI standard 5.0**. CTest also uses `llvm-link`, `llvm-extract` and
Python 3.9 or later. The reference build uses MPICH 5.0.3. A product version
such as Open MPI 5.0.11 does not establish support for MPI standard 5.0.

The optional [bootstrap script](scripts/build-mpich.sh) downloads a pinned
MPICH archive, verifies its SHA-256 and builds a CPU installation under
`build/deps/mpi`. It needs the normal MPICH build tools, curl, make and tar.
Skip it if MPI 5.0 is already available. Keep the launcher, compiler wrapper,
headers and libraries from one installation.

```sh
bash scripts/build-mpich.sh
export PATH="$PWD/build/deps/mpi/bin:$PWD/.lake/build/bin:$PATH"
cmake -S . -B build/native -DCMAKE_BUILD_TYPE=Release \
  -DMPI_C_COMPILER="$(command -v mpicc)" \
  -DMPIEXEC_EXECUTABLE="$(command -v mpiexec)"
cmake --build build/native -j 4
```

If CMake is missing, a local build tool installation is sufficient. Run
`python3 -m venv build/deps/venv`, then
`build/deps/venv/bin/pip install cmake==3.31.6` and
`export PATH="$PWD/build/deps/venv/bin:$PATH"` before configuring.

If CMake cannot find the LLVM installation, add
`-DLLVM_CONFIG=/absolute/path/to/llvm-config` to the configure command.
Shared LLVM is the default. The [Linux ARM64 build](docs/multihost.md#build-and-replay)
uses `-DLLVOS_STATIC_LLVM=ON` with the LLVM component archives and system
libraries. GNU/Linux builds with GCC also need a shared `libc++abi.so.1`.
The native commands locate their own link settings. To select a different
build for the standalone Lean CLI, set `LLVOS_LINK_CONFIG` to the absolute
path of its `llvos.link`. Rebuild with CMake after changing the Lean or
native sources to keep the compiler and the embedded runtime in sync.

On the tested Apple Silicon host the embedded libfabric sockets provider
occasionally blocked during MPICH finalization. Select its TCP provider for
this configuration with `export FI_PROVIDER=tcp` before launching or testing.
Use the site's provider configuration on a cluster.

## Install and check the tools

Install under a private prefix and try the supplied example. This
subshell selects the installation for one run. No system directory or
shell startup file needs to change.

```sh
(
  set -eu
  unset LLVOS_LINK_CONFIG LLVM_CONFIG
  work=$(mktemp -d)
  cmake --install build/native --prefix "$work/sdk"
  export PATH="$work/sdk/bin:$PATH"
  llvos doctor
  llvos-as "$work/sdk/share/llvos/examples/profile.llo" -o "$work/job.bc"
  llvos "$work/job.bc" -o "$work/job"
  mpiexec -n 3 "$work/job" --llvos-arg=N=512
)
```

Move the whole prefix together. Keep the configured external toolchains
and libraries available, including MPI if built under `build/deps/mpi`.
For compute nodes see [runtime installation and diagnostics](docs/toolchain.md#installing-and-checking-dependencies).

## Run distributed programs with LLVOS

After the native build, select the tools for this shell only. The first
launch reads [the mixed source](examples/llvm-worker.llo) on every rank.
The second reads optimized bitcode on rank zero and distributes the
checked program. The last uses an executable built directly from that file.

```sh
saved_path=$PATH
export PATH="$PWD/build/native/bin:$PATH"
work=$(mktemp -d)
mpiexec -n 3 llvos-lli --llvos-per-rank examples/llvm-worker.llo
llvos-as examples/llvm-worker.llo -o "$work/worker.bc"
llvos-dis "$work/worker.bc" -o "$work/worker.ll"
llvos-opt -O2 "$work/worker.bc" -o "$work/optimized.bc"
mpiexec -n 5 llvos-lli --llvos-broadcast "$work/optimized.bc"
llvos "$work/optimized.bc" -o "$work/worker"
mpiexec -n 5 "$work/worker"
export PATH="$saved_path"
```

Each launch prints a bulk sum of **20**. At five ranks, PIDs 0 through 4
also print 0, 1, 3, 6 and 10. Line order across ranks can vary.
Ordinary LLVM input uses the configured stock commands. Stock `llvm-dis`,
`llvm-as` and `opt -O2` preserve the distributed program. `llvos-opt -O2`
also requests optimization of each rank's compute functions at JIT time.
The default directory leaves the LLVM command names available to LLVM.
For existing scripts, opt in to [LLVM compatibility aliases](docs/toolchain.md#llvm-compatibility-aliases)
by prepending `build/native/compat/bin` to `PATH` for that script.

For distributed `llvos-lli`, install the matching native tools on the compute
nodes. With `--llvos-broadcast`, receivers need only `llvos-lli` (copy the
dereferenced executable) and `llvos-run` side by side, plus the same
runtime libraries as a generated executable. Only the rank reading a
mixed source needs the LLVM assembler and disassembler. See the
[input modes and deployment instructions](docs/toolchain.md#running-on-multiple-ranks)
for missing files, pipes and hosts without a shared directory.

## Run one program at several sizes

The [profile example](examples/profile.llo) computes a square root for
each index and sums blocks of 256 results. Assemble and link it once.
Choose the number of elements independently of the MPI rank count.

```sh
(
  set -eu
  export PATH="$PWD/build/native/bin:$PATH"
  work=$(mktemp -d)
  llvos-as examples/profile.llo -o "$work/profile.bc"
  llvos --inspect "$work/profile.bc"
  llvos --inspect "$work/profile.bc" 3 0 --llvos-arg=N=512
  llvos "$work/profile.bc" -o "$work/profile"
  llvos --run-ref "$work/profile.bc" 3 --llvos-arg=N=256
  mpiexec -n 3 llvos-lli --llvos-broadcast --llvos-arg=N=512 "$work/profile.bc"
  mpiexec -n 1 "$work/profile" --llvos-arg=N=512
  mpiexec -n 3 "$work/profile" --llvos-arg=N=65536 > "$work/large.txt"
  wc -l < "$work/large.txt"
  tail -1 "$work/large.txt"
)
```

The first inspection shows `%N` and its minimum of 256. The second
shows a 512-element region and the calls predicted for rank 0 of 3.
See [the inspection guide](docs/toolchain.md#inspecting-a-distributed-program)
to connect the source line to the functions that ORC optimized.

The first block yields `f0x40a544ec3a9a7344`. At 512 elements both
runs also print `f0x40b37d82b2245ead`. The large run prints 256 lines,
ending in `f0x40eff7f6a828beba`. Use positive multiples of 256 for this
loop. A partial block fails its window check before transfer.
See [boot parameters](docs/control.md#boot-parameters) for the binding
rules and [trace replay](docs/toolchain.md#binding-a-boot-parameter)
for checking the same input again.

## Inspect and replay a native launch

```sh
llvos examples/memory.llo -o a.out
mpirun -np 1 ./a.out
LLVOS_TRACE=1 mpirun -np 2 ./a.out
mpirun -np 3 ./a.out
ctest --test-dir build/native --output-on-failure
```

At one rank every window is local. At two ranks each owns four elements.
The crossing read combines local access with a
[short remote message](docs/llo.md#window-routes). Contributions go back to
the owner for addition. At three ranks the last rank participates with zero
elements. Output line order across ranks is unspecified.

To [check the actual Window protocol](docs/window-traces.md), capture a
small job in a new private directory. The files contain the checked program
and complete Window data. Use a matching version of the compiler and binary.

```sh
trace=$(mktemp -d)
LLVOS_WINDOW_TRACE="$trace" mpirun -np 3 ./a.out
llvos --check-window-trace examples/memory.llo 3 "$trace"
```

For [exchange and reduction](docs/protocol-traces.md), capture two
overlapping exchanges that share tag 0 and wait in reverse order. Lean
checks all 14 deliveries and both sums, including intermediate values.
Rebuild existing distributed executables for adapter ABI 12.

```sh
llvos examples/protocol.llo -o build/protocol
trace=$(mktemp -d)
LLVOS_PROTOCOL_TRACE="$trace" mpirun -np 2 ./build/protocol
llvos --check-protocol-trace examples/protocol.llo 2 "$trace"
```

The [2×3 grid](examples/grid.llo) issues four directional exchanges, waits
in reverse order and checks the north shift by reduction and owner-side
addition. Both sums are 15. [Missing neighbors](docs/llo.md#grid-neighbors)
retain their slots and supply zero on input.

```sh
llvos examples/grid.llo -o build/grid
mpirun -np 3 ./build/grid
```

For [mixed programs](examples/mixed.llo), set both recording variables to
the same fresh directory and use `llvos --check-traces FILE N DIRECTORY`.
Lean also matches values published by a process to the contributions
actually read by `window.add`.

To [check resource lifetimes](docs/lifetime-traces.md) from `MPI_Init_thread`
through `MPI_Finalize` and JIT disposal, relink the program and capture
one file per rank. The example shares a field between two exchanges.

```sh
llvos examples/lifetime.llo -o build/lifetime
trace=$(mktemp -d)
LLVOS_LIFETIME_TRACE="$trace" mpirun -np 3 ./build/lifetime
llvos --check-lifetime-trace examples/lifetime.llo 3 "$trace"
```

Use `--rejected` on the lifetime check for a coordinated preparation
failure. With process, Window and lifetime recording enabled together,
`llvos --check-traces FILE N DIRECTORY --lifetime` also checks request
retirement and Window control events across streams.

For [multi-host verification](docs/multihost.md), enable `LLVOS_HOST_TRACE`
as well. Gather each rank's four files in one directory and run
`llvos --check-multihost-traces FILE N DIRECTORY`. The checker requires
two or more kernel boot IDs. The [mixed example](examples/multihost.llo)
exercises mapped memory, messages, RMA, two exchanges, additive Windows
and a reduction in one job. The [opt-in test](scripts/test-apple-mpi.sh)
builds two Linux VMs on one Apple Silicon Mac and compares the observed
MPI calls with the Lean model and independent PMPI probes.

To exercise capacity checks, run the same binary with a 32-byte limit for
each rank's live arena storage. The first command must reject the placement
before entering user code. The second fits.

```sh
LLVOS_ARENA_LIMIT_BYTES=32 mpirun -np 1 ./a.out
LLVOS_ARENA_LIMIT_BYTES=32 mpirun -np 2 ./a.out
```

To change placement without relinking, use the [launch policy](docs/llo.md#launch-policy).
This example puts PID 0 on rank 2 and leaves rank 1 idle. Both reductions
still include all three ranks. The six-word allocation fills the 48-byte
host budget when all ranks run together.

```sh
llvos examples/mixed.llo -o build/mixed
(
  export LLVOS_PLACEMENT=2,2,0,2,2 LLVOS_HOST_LIMIT_BYTES=48 LLVOS_WINDOW_DISABLE=rma
  llvos --run-ref examples/mixed.llo 3
  mpirun -np 3 ./build/mixed
)
```

## Verification and scope

* [FinSystem](FinSystem.lean) implements finite quivers, paths, morphisms,
  coproducts, topologies and placements with exact, duplicate-free fibers.
  [Mathlib proofs](proofs/FinSystemProofs.lean) register the category,
  the path-functor correspondence and the discrete/forgetful adjunction.
* [CoTangent](CoTangent/Borrow.lean) defines read, write and accumulation
  loans in one dependency-free Lean library. [The laws](CoTangent/Laws.lean)
  prove the transpose of copy and the validity of partial sums. Try
  [five logical writers with overlapping ranges](examples/cotangent.llo).
* [The source verifier](LLVOS/Verify.lean) and [numeric checker](LLVOS/Checked.lean)
  produce a `CheckedProgram` with evidence of IR validation and a closed
  abstract lifecycle. The launcher checks global image equality before
  discovering shared domains and rechecks the IR before specialization.
* [Ownership preservation](LLVOS/Ownership.lean) proves one named owner
  per live word at every source cut, including erased splits and merges.
  It matches outstanding loan tickets across erasure and carries the
  exclusion rule through [CPU placement](LLVOS/Ownership/Placement.lean).
* [Control-flow admission](LLVOS/Control/Check.lean) checks every edge
  against its destination's entry state. [Linear transfers](LLVOS/Control/Linear.lean)
  preserve outstanding tickets on branches and back edges. [Rank projections](LLVOS/Control/Protocol.lean)
  account for decisions and [receipt rights](LLVOS/Control/Rights.lean).
  [Replay](LLVOS/Control/Replay.lean) recomputes the path from logical data
  and checks it against each rank's recorded events.
* [FinSystem ports](FinSystem/Port.lean) and [protocol projections](LLVOS/Protocol.lean)
  establish matching peer queues, PID coverage, World operation order and
  recovery of the original instructions. Try [two overlapping exchanges](examples/protocol.llo)
  and inspect the [proof scope](docs/protocol.md#proof-scope).
* [Native protocol replay](LLVOS/Protocol/VerifyTrace.lean) checks posting
  order, receive statuses and values, joins and the actual inputs to
  integer `MPI_Reduce`. For accepted runs, `CheckedTrace.exchange_reduce` proves
  that the sum includes each active source once with zeros at boundaries.
  On a ring or a periodic axis this preserves the original sum. A separate
  [PMPI test](tests/protocol_profile.py) observes calls at the MPI boundary.
* The [distributed butterfly](LLVOS/Butterfly.lean) pairs logical neighbors
  from the low bit up. [Floating-point replay](LLVOS/Protocol/FPReduction.lean)
  checks each contribution, rounded addition and root. For identical
  inputs by PID, `CheckedTrace.fpReduce_eq` proves equality across placements.
  [Bit-level tests](tests/floating.py) cover both precisions on native MPI.
* [Window schedules](docs/window-protocol.md) connect original add instructions
  and logical PIDs to the owner of each word. Lean proves exact delivery at
  the final close and equality of the grouped i64 sum with the source sum.
  [Overlapping epochs](examples/epochs.llo) exercise repeated values, an
  unused handle and independent commits on two allocations.
* [Native Window replay](docs/window-traces.md) checks ordered rank events,
  MPI payloads, synchronization and owner updates. For accepted observations,
  [`CheckedTrace.refines`](LLVOS/Window/VerifyTrace.lean) connects the received
  keys and actual additive effect to the checked program. A separate
  [PMPI test](tests/window_profile.py) checks the runtime hooks.
* [Lifetime replay](LLVOS/Lifetime/Refinement.lean) checks the World
  lifecycle, field reader counts and resource dependencies at each rank.
  `CheckedTrace.quiescent` establishes that only the JIT remains live
  at finalization on a successful run. [PMPI tests](tests/lifetime_profile.py)
  track real request slots, windows and communicators through shutdown.
* [The reference interpreter](LLVOS/Reference.lean) gives small
  programs sequential semantics. It materializes complete test regions.
* [The native runtime](native/Runtime.cpp) runs short spawns and launches inline and uses
  two CPU threads per rank for longer jobs. Only the initializing thread
  calls MPI. The runtime supports nonblocking ring and grid shifts, reduction,
  [shared mappings and RMA](native/Memory.cpp),
  explicit messages and owner-side addition. The [integration suite](tests/native.py)
  runs binaries from an empty directory and checks the results against Lean.
* [Two independent Linux kernels](docs/multihost.md) on **one physical Mac**
  exercised MPI across virtual hosts. Physical cluster performance and
  hardware fabric behavior remain untested.
  Native code, the FFI, LLVM, MPI, progress and the generated code remain
  trusted. CUDA execution, arbitrary LLVM as distributed workers, dynamic process creation
  and the full [MPI inventory](docs/mpi-5.0-procedures.csv) are outside this
  prototype. Use trusted input and native dependencies only.

Mathlib is separate from the executable. Run the
[proof job](docs/ci.md#proofs) from a fresh clone with
`bash scripts/ci.sh proofs`. With the project and proof libraries already
built, run `python3 -B proofs/check_axioms.py` to require one result per
[listed declaration](proofs/Audit.lean) and reject unexpected axioms.

The [original concept](concept/) remains available as a historical comparison.
Its offline compiler emits a directory of modules. The new compiler also
accepts [its input](concept/squares.llo) directly.

## License

Copyright 2026 LLVOS Project Contributors

LLVOS is licensed under the [Apache License, Version 2.0](LICENSE).
See [NOTICE](NOTICE) for attribution.
