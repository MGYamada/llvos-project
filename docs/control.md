# LLVM input and runtime control

> Historical design and [source snapshot](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096).
> For the current compiler, see [LLO 1 on LLVM and MPI](llo1-llvm.md).

LLVOS uses the same input rules for `.ll` and `.llo`. The choice of entry
point determines how a module runs.

| Input | Check | Execution |
| --- | --- | --- |
| Ordinary LLVM text, including a library | LLVM 23.1.7 assembler and verifier | Link the module's own `@main` for the host |
| LLO with `define llo @boot()` or `define llo @boot(i64 %N)` | Lean process, ownership and protocol checks | Lean reference or a distributed MPI executable |
| Both LLVM definitions and an LLO entry | LLVM checks the ordinary portion. Lean also checks imported workers and `@boot`. | The distributed entry runs, even with a function named `@main` |
| [Distributed bitcode or its disassembly](toolchain.md#bitcode-format) | LLVM verifies the module. Lean rechecks the canonical ABI 8, 9 or 10 image and derives the shared-memory requirements. | Reference execution, MPI with `llvos-lli` or a linked launcher |

For the native build, the same input selection applies to `--check`,
`--run-ref`, rank IR inspection, replay and executable generation. A
stored single-block program retains its recorded representation. The
container version and JIT policy live outside the image compared by replay.
Whole-program bitcode currently contains one distributed entry. Linking
several distributed modules or distributed object files is outside this scope.

## Ordinary modules

After `lake build`, put `.lake/build/bin` on `PATH`. The CLI looks for LLVM
23.1.7 tools using `LLVM_CONFIG`, the `llvos.llvm` file next to the CMake
link configuration, or a matching `llvm-config` on the search path. Set
`LLVM_CONFIG` to the absolute path of the desired `llvm-config` executable
to override discovery. Without a CMake configuration the host driver is
`CC`, defaulting to `cc`. The original LLO instructions and LLO-only
control graphs can be checked and interpreted with just Lean.

```sh
work=$(mktemp -d)
printf '%s\n' 'define i32 @main() { ret i32 0 }' > "$work/example.ll"
cp "$work/example.ll" "$work/example.llo"
llvos --check "$work/example.ll" --json
llvos --check "$work/example.llo" --json
llvos --emit-llvm "$work/example.llo" 1 0 | cmp - "$work/example.ll"
llvos "$work/example.llo" -o "$work/example"
"$work/example"
```

The [reader](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Reader.lean) sends the original bytes to `llvm-as`,
including metadata, attributes, target information, comments and line
endings. Quoted names, strings, comments and ordinary functions called
`@boot` or `@identity` have their LLVM meaning. For ordinary textual input
`--emit-llvm` returns the verified original bytes. Its numeric arguments
are part of the common CLI. Every valid textual module for the pinned
LLVM reader is in scope. A discrepancy is a compatibility bug.
[The differential tests](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/llvm_input.py) exercise a finite corpus.
For ordinary bitcode the native build uses `llvm-dis` to recover the IR
and verifies it with the same assembler before reporting success or
emitting IR. Linking performs that verification during object generation.

Host compilation uses `llc -filetype=obj -relocation-model=pic` on the
verified bitcode and the system linker driver. It adds no LLVOS or MPI
initialization. A library can pass checking without a `main`. Code
generation needs a supported target and linking needs a compatible host
entry point and resolvable dependencies. An application with its own
libraries may need a separate link command. Distributed inspection,
reference execution and trace replay require an LLO entry.

## LLVM workers

[llvm-worker.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/llvm-worker.llo) contains an ordinary
triangular-number function with a `switch` and a loop, a host `@main`,
and an LLO entry. Try the same function on both paths.

```sh
work=$(mktemp -d)
sed '/^define llo /,$d' examples/llvm-worker.llo > "$work/host.ll"
llvos "$work/host.ll" -o "$work/host"
status=0
"$work/host" || status=$?
test "$status" = 10
llvos --run-ref examples/llvm-worker.llo 5
llvos examples/llvm-worker.llo -o "$work/jobs"
mpiexec -np 5 "$work/jobs"
```

The host computes the sum up to 4. The distributed example uses `spawn`
for the individual PIDs and `launch` for a bulk write. The five values
are 0, 1, 3, 6 and 10. The window sum is 20.

Keep `system` and `protocol` declarations and the `define llo @boot`
header on their own lines. The [mixed reader](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Mixed.lean)
replaces extension lines with blank lines and verifies the remaining
LLVM module. The [importer](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/SSA/Inline.lean) reads canonical
`llvm-dis` output for the functions called by `spawn` or `launch`.
Unrelated functions remain subject to the ordinary LLVM verifier.

* Imported functions take one argument and return one value. Each can
  be `i64`, `float` (LLO `f32`) or `double` (LLO `f64`). Direct calls
  to compatible definitions in the same module can be inlined. Formal
  parameters and local names are fresh for each call. Quoted LLVM
  parameters, registers and labels may contain spaces and punctuation.
  A continuation
  `phi` merges return values, including multiple returns on a back edge.
  Expansion checks the whole call chain and bounds it at 64 levels and
  65,536 source instructions counted with repeated calls.
* Integer computations use widths `i1` through `i64`, modular
  `add`, `sub`, `mul`, bitwise `and`, `or`, `xor`, constant-count
  `shl`, `lshr`, `ashr`, signed and unsigned `icmp` predicates,
  `select`, `trunc`, `zext` and `sext`. A shift amount must be less
  than the operand width. LLVM `icmp` produces `i1`. Existing LLO
  `eq` and `ult` still produce `i64` values 0 and 1.
* Floating computations include `fadd`, `fsub`, `fmul`, `fdiv`, `uitofp`
  from `i64`, `fpext`, `fptrunc` and the scalar intrinsics
  `llvm.sqrt.f32` and `llvm.sqrt.f64`. LLVM `fcmp` yields an `i1`
  for branches and `select`. A floating `phi`, selection or direct
  argument copy preserves the chosen bits. At a worker return, only
  a NaN produced by arithmetic or conversion is canonicalized. The
  [sixteenth-root example](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/sqrt-loop.llo) calls a helper on
  each of four loop iterations, in both a spawn and a bulk launch.
  Fast-math flags, bit reinterpretation and external math calls are
  rejected. Loop termination remains the programmer's responsibility.
* Workers have a closed set of replayable operations. The importer
  rejects recursion, indirect or unresolved calls, memory effects,
  unmodeled attributes, arithmetic flags such as `nsw`, poison and
  undefined operands. Such functions can still be part of a standalone
  LLVM module. Existing [LLO floating workers](llo.md#floating-point-values)
  retain their conversions, precision and rounding rules.
* After LLVM verification, the importer discards instruction attachments
  of kinds `!dbg`, `!llvm.loop`, `!prof`, `!unpredictable` and `!annotation`,
  including combinations on one instruction. Other kinds are rejected
  by name. For example, `!range` can make a result poison.
* Labels and registers become numbers in the stored graph. The verifier
  checks widths, definitions, dominance, successors, reachable blocks,
  and the exact incoming edges of each `phi`. It repeats these checks
  on the numeric image before JIT compilation.

### Clang-generated integer workers

The [twice function](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/fixtures/clang/twice.c) returns `x + x` as an
unsigned long on ARM64. Use Clang 23.1.7 to generate the LLVM part, then
append the [distributed entry](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/fixtures/clang/boot.llo). These
commands start at the repository root after the native build.

```sh
work=$(mktemp -d)
llvm_bin=$(head -n 1 build/native/llvos.llvm)
fixture=tests/fixtures/clang
"$llvm_bin/clang" -O2 -S -emit-llvm "$fixture/twice.c" -o "$work/twice.ll"
cat "$work/twice.ll" "$fixture/boot.llo" > "$work/job.llo"
build/native/bin/llvos --run-ref "$work/job.llo" 3
build/native/bin/llvos-as "$work/job.llo" -o "$work/job.bc"
build/native/bin/llvos-opt -O2 "$work/job.bc" -o "$work/fast.bc"
mpiexec -n 3 build/native/bin/llvos-lli --llvos-broadcast "$work/fast.bc"
```

You can also pass `-O0` to Clang. Without Clang, use one of the
[ARM64 fixtures](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/fixtures/clang) for macOS or Linux in place
of `"$work/twice.ll"` in the `cat` command. The five PIDs at site 0
return 0, 2, 4, 6 and 8.
PID 0 prints the Window sum 20 at site 4, followed by 0 and
18446744073709551614 for the two wraparound cases. Here Clang's `-O2`
optimizes the input IR and `llvos-opt -O2` selects the distributed JIT policy.

At `-O0`, Clang spills its argument to a local variable. The
[importer](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/SSA/Inline.lean) recognizes one `alloca i64` in a
single-block `i64 (i64)` function. The address must be used only for
one plain store of the argument followed by one or more plain `i64`
loads. Each access must respect the allocation's alignment. The importer
replaces those loads with the argument before inlining and checking the
graph. Aliases, other uses of the pointer, `volatile` and `atomic`
accesses are rejected. This also applies to reachable helpers.

At `-O2`, Clang emits `shl i64 %0, 1` with the [return attribute](https://llvm.org/docs/LangRef.html#parameter-attributes)
`range(i64 0, -1)`. The upper endpoint is exclusive. Doubling clears the
low bit, so the all-ones value is impossible. The [importer](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/SSA/Attributes.lean)
checks each return, including those of inlined helpers, against the
validated numeric graph. It accepts a nonempty `range(i64 0, U)` when
each returned literal or upper bound for a direct, unflagged constant
left shift is below `U` in unsigned order. Parameter ranges, unsupported
return ranges, `nsw` and `nuw` remain outside the subset.

For a fully integer graph the importer recognizes Clang's `ssp`,
frame pointer, stack protector buffer size, `"no-trapping-math"="true"`
and target CPU, feature and tuning settings. The checked graph has no
stack allocations, floating-point operations or target-specific calls.
The JIT generates code for the executing host. These producer settings
are not copied into the image.

## Boot parameters

Declare read-only integer inputs of width 1 through 64 or floating
inputs of type `f32` or `f64`. For example,
`define llo @boot(i64 %N, i64 %M, i32 %seed, i1 %enabled) {` declares
the four inputs of [parameters.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/parameters.llo). The
single-size form is `define llo @boot(i64 %N) {`.
The name can be any fresh identifier except `%rank`, `%size`, `%nodes`,
`%pid` or `%index`. `%N` is uniform across ranks. It is independent of
both the MPI world size and the number of logical processes.
Supply `--llvos-arg=N=512` to [execution, inspection and replay](toolchain.md#binding-a-boot-parameter).
Repeat the option for each declared input, in any order. Use ASCII
decimal digits in the range 1 through 1152921504606846975 (2^60 − 1)
for any allocation extent and for a solitary `i64`. Other integer values
use the unsigned range of their declared width, including zero. `i1`
accepts `true` and `false` as well as 1 and 0. `@boot()` retains its
no-argument interface.

For `@boot(f64 %alpha, f32 %tol)`, try `--llvos-arg=alpha=0.5` and
`--llvos-arg=tol=f0x39800000`. Use the same [floating literals](llo.md#floating-point-values)
as in the source. Each rank rounds a decimal once to its declared precision.
Binding and replay compare the resulting bits, so equivalent spellings
agree and `+0` and `-0` remain distinct. Text inspection prints floating
arguments as `f0x` literals. The numeric `value` in JSON is the unsigned
bit pattern.

* Use the parameter as the length in `%x = alloc f64 %N across all`
  or in integer control instructions such as `%more = icmp ult i64 %next, %N`.
  An extent must be `i64`. Several allocations can share a length or use
  distinct lengths. `alloc.shared`, `alloc.local`,
  split positions and window counts still require literals.
* For the original single `i64` signature, compute a control register
  before using the parameter as a window offset. For example,
  `%last = sub i64 %N, 1` gives the offset of the last element in a
  region of length `%N`. A [slice kernel](slice-kernels.md) can take
  the single `i64` parameter directly as its final scalar.
  Other signatures can use a matching input directly at a scalar use. Widen
  narrower integers explicitly, for example `%wide = zext i32 %seed to i64`.
* `llvos --check FILE` without a binding checks structure and reports
  the [unbound parameters](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/diagnostics.md#version-1). The checker tracks
  fixed prefixes and suffixes ending at `N`. It checks the graph at the
  largest legal extent without allocating the region and records a lower
  bound for nonempty splits and explicit subranges. A program requiring
  a parameter-sized region to match an arbitrary fixed length can fail
  this check. Use the same parameter for matching extents. When a branch
  depends on the parameter, protocol analysis keeps both outcomes until
  the value is known. Use [`--inspect`](toolchain.md#inspecting-a-distributed-program)
  to compare the unbound shape with a concrete rank projection.
* `llvos --check FILE --llvos-arg=N=512` checks the resulting concrete
  graph and protocol. This does not execute any loops or predict transport
  availability. For [profile.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/profile.llo), `N=255` fails
  the minimum size check. `N=257` passes that check, then fails on the
  second 256-element read before it transfers any data. Earlier output
  may already be visible.

The [template implementation](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Template.lean) rechecks
the concrete program for every binding. Lean proves the arity, each
scalar's range, the extent limits for signed byte displacement, and
valid slice lengths. It relates a successful binding to the exact graph
and protocol that passed checking. The [integration test](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/boot_args.py)
separately checks the native MPI agreement, memory limits, output bits
and replay. Reference execution computes the logical result using local
memory. Only native launch checks the actual [memory budgets](#memory-budgets)
and available transports.

## Boot blocks and runtime values

A label occupies its own line, such as `entry:`. The implicit first
block of `@boot` is `%0`. The entry has no predecessor. Both forms use
the [same graph verifier](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Verify.lean), even for a single
block. For example, `%job = launch @fill(i64 %size) write %buf` works
with either spelling. A `launch` using `%rank` is rejected in both cases.
Each block starts with its `phi` instructions and ends with exactly one of the
following terminators. Put the closing brace on a separate line.

```llvm
br label %next
br i1 %test, label %yes, label %no
switch i64 %value, label %default [
  i64 0, label %zero
  i64 1, label %one
]
ret void
```

A `switch` needs distinct case values. When several edges from one
predecessor reach the same destination, repeat the same `phi` input for
each edge. A `br` or `phi` can continue after a comma on the next line.
All `phi` inputs are read from the old environment before any destination
is written. The same rule applies on a loop back edge.

The graph can compute with the worker integer operations. Its initial
`i64` values are `%rank` (this physical rank), `%size` (World size) and
`%nodes` (logical system size). In a `spawn` argument, the original
`%pid` and `%rank` still refer to the logical instance and the physical
rank executing that instance. A bulk `launch` can use `%index`.
Computed `i64`, `f32` and `f64` arguments to a spawn, a launch or
`window.add` must be uniform. A field can carry a different value per
PID where the operation accepts fields.

* `%s = reduce.add TYPE %v on all` and `%s = window.sum TYPE %w on all`
  each produce a replicated field and an
  ordinary scalar register with the same bits, even on ranks with no
  PIDs. `release %s` ends ownership of the field. The register remains
  usable in comparisons, arithmetic and uniform worker arguments.
* `%s = reduce.add TYPE %v` produces a field at PID 0. Read its value
  with `%x = extract TYPE %s on 0` on the owning rank. In general
  `extract` requires a field covering that PID and a path confined to
  its owner under the actual placement.
* [feedback.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/feedback.llo) uses a running sum, a
  `switch` for an early exit and a loop-carried integer. The final
  result controls a bulk write. On 1, 2 or 3 ranks the output is 212.
  On 4 or 5 ranks it is 20.

### Floating control registers

Use `fadd`, `fsub`, `fmul`, `fdiv`, `sqrt`, `fcmp`, `select` and `phi`
on `f32` or `f64` in boot blocks. Convert with `uitofp i64`, `fpext`
and `fptrunc`. A boot `fcmp` returns `i1`, suitable for `br`. The
[gradient example](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/gradient-descent.llo) updates a coefficient
on the back edge, using a residual computed by the distributed program.

```llvm
  %grad = window.sum f64 %r on all
  close %r
  %step = fmul f64 %grad, %rate
  %next = fsub f64 %theta, %step
  %square = fmul f64 %step, %step
  %stop = fcmp olt f64 %square, 1.0e-8
  br i1 %stop, label %done, label %loop
```

Each arithmetic operation or conversion rounds in its declared result
type and canonicalizes a computed NaN. Loads, broadcasts, `phi` and
`select` preserve the chosen bits. A comparison that depends on
`%rank` or a local `extract` still follows the [rank rules](#rank-protocols).
To print a computed scalar once, spawn an identity worker on PID 0 and
wait for its result. Plain `print` reads a live field and leaves it available.

## Linear joins and loops

[control.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/control.llo) branches on a replicated sum.
Both arms lend the same eight words for writing. Exactly one task is
issued. The join moves its ticket and the following wait returns the loan.

```llvm
two:
  %x = launch @fill(i64 2) write %a
  br label %join
five:
  %y = launch @fill(i64 5) write %a
  br label %join
join:
  %job = phi ticket [ %x, %two ], [ %y, %five ]
  wait %job
```

A linear `phi` takes `ticket`, `field`, `region`, `slice`, `window`
or the inferred resource kind `resource`. The `llo.` prefix is optional.
The selected predecessor must own each input exactly once. A moved name
is unavailable at the destination. Matching kinds, element types, PID
membership, allocation, range, access mode and associated loans are
required where applicable. An exchange can move together with its
borrowed field. A stencil transfers all its input reads with its output task.
A deferred contribution remains charged to its open accumulation group.
A group of `phi region` instructions may permute whole allocations with
the same length, element type and storage kind. Each allocation must
occur once and have no outstanding loans. The edge transfers the handles
simultaneously, so a pair of buffers can swap roles without copying data.
A slice must retain its original allocation.

Only ordinary values may pass through scalar `select` and arithmetic.
LLO handles cannot escape through an LLVM pointer, memory store or
function call. A wait before the join on each mutually exclusive arm
is also valid. The checker rejects two waits on one path, duplicated
inputs, a changed slice, a missing return and an extra live allocation
at a loop header. Unborrowed fields can expire at scope exit. Each
other outstanding obligation must be settled on every return path.

[control-loop.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/control-loop.llo) carries one outstanding
write from the first entry and every back edge. With `N` additional
iterations it issues and waits for `N + 1` tasks. The static loan
environment is compared at each inbound edge. The [native runtime](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Control.cpp)
issues fresh dynamic identifiers on every visit. [field-loop.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/field-loop.llo)
uses a field `phi` for four grid updates. The final sums are 96 on the
open grid and 256 after changing the declaration to `grid 3 3 periodic both`.
See [ownership](ownership.md#control-flow-and-transfers) for the proof boundaries.

## Rank protocols

An explicit declaration assigns one decision to a physical rank and a
set of receipt rights to other physical ranks. `all` means every other
rank, including ranks with no PIDs. An explicit list must be nonempty,
duplicate-free and exclude the deciding rank.

```llvm
protocol %choice = choice i1 from 3 to all
```

In [decision.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/decision.llo), the `%rank` comparison selects
the owner and receiver paths. The owner reads PID 0 and calls
`%sent = decide i1 %below, %choice`. Each other rank executes
`%got = receive i1 %choice`. The merge
`%again = phi i1 [ %sent, %send ], [ %got, %recv ]` carries a confirmed
decision into the branch that controls the next reduction.

1. The owner sends the decision ID, generation and bit to each named
   recipient. Each `receive` consumes one right after a matching receive
   completes and acknowledges that delivery. A send alone leaves every
   receipt right outstanding.
2. The owner validates every confirmation before sending any continuation.
   A participant resumes with the agreed bit. The generation advances for
   the next visit. The handshake uses World tags 5, 6 and 7, no extra
   output and no implicit World barrier.
3. [subgroup.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/subgroup.llo) uses `from 3 to [0]`.
   Ranks 1 and 2 continue independently. [choices.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/choices.llo)
   uses two partially overlapping groups. Rank 0 receives the first bit
   and decides the second. A rank participates in its projected subsequence
   in declaration order. Synchronization never discharges a task ticket.

Each rank-dependent region has one issuing split, finite local paths and
a common join or return. It can contain integer computation, private
storage, local field observations, decisions and receipts. Distributed
resource operations and collective waits need a uniform path. A local
region can be inside a loop with a uniform back edge. Independent local
cycles, mismatched procedures and divergent collective order are rejected.
This is a conservative protocol check. It cannot prove termination of
arbitrary computations or guarantee MPI progress.

[Projection](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Protocol.lean) evaluates rank and launch
constants and explores both outcomes of unknown conditions. A rank's
remaining procedure must agree at every join. `Route.account` proves
that each finite path consumes a prefix of the projected rights.
`Bound.conforms` covers every complete admitted local route.
[`Rights.resume_iff`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Rights.lean) requires all matching
receipts. Equal bits on successive visits still have different generations.
The order of actual deliveries does not affect the result.

## Memory budgets

A rank can own a private zero-initialized buffer inside a local path.
The count is positive and offsets are literal word indices starting
at zero. Loads produce rank-local integers. A release consumes the buffer.
Every join requires the same live buffer identities and sizes.

```llvm
%mem = alloc.local i64 8
local.store i64 %rank to %mem, 7
%value = local.load i64 %mem, 7
release %mem
```

The [storage check](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Budget.lean) includes carried
allocations and the peak during each loop body. It separates mutually
exclusive uniform paths and sums per-rank peaks within a shared-memory
domain. Under a host limit, a distributed arena release synchronizes the
domain. A private release allows another rank to remain active on an
earlier local operation. [private.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/private.llo) therefore
requires 128 host bytes for ranks 0 and 1 together, 64 per active rank.
For more than 64 incomparable histories at one point the checker uses a
conservative componentwise upper bound. A budget that cannot be established
is rejected before workers start. The reference interpreter checks logical
results independently of host transport and byte limits.

## Inspection and replay

Build and link with the [native instructions](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/README.md#build-the-native-compiler-and-runtime).
Keep the placement, host limit and transport policy consistent across
launch, inspection and replay. The following example assigns five logical
PIDs to four ranks. PID 0 belongs to rank 3. Rank 1 receives each decision
despite having no PIDs.

```sh
work=$(mktemp -d)
src=examples/decision.llo
llvos "$src" -o "$work/decision"
export LLVOS_PLACEMENT=3,0,2,3,0
llvos --run-ref "$src" 4
llvos --emit-protocol "$src" 4 1
llvos --emit-windows "$src" 4 1
llvos --emit-llvm "$src" 4 1 > "$work/rank1.ll"
mkdir "$work/run"
LLVOS_PROTOCOL_TRACE="$work/run" LLVOS_WINDOW_TRACE="$work/run" \
  LLVOS_LIFETIME_TRACE="$work/run" mpiexec -np 4 "$work/decision"
llvos --check-traces "$src" 4 "$work/run" --lifetime
unset LLVOS_PLACEMENT
```

The successive sums are 5, 10 and 20. The program prints the last one
on rank 3. Inspection includes `control`, `blocks`, `successors`,
`choices`, per-rank `procedures` and `peakArenaBytes`. The arrays of
projected data operations and Window commands are templates in first-visit
block order. Only the selected path executes. The JIT retains SSA branches
and loops and can outline runs of up to 512 resource callbacks.

Each rank writes its own stream. `flow-block`, `flow-edge` and `flow-ret`
record the path relative to the step in the distributed sequence.
`flow-read`, `flow-argument`, `flow-print` and `flow-local` record
observations, dynamic worker inputs and private operations. Each choice
records `flow-decide`, `flow-receive`, `flow-confirm` and `flow-sync`
at the appropriate ranks. The record includes its generation. Replay
checks per-rank ordering and cross-rank dependencies without requiring
a common clock. Private operations also appear in the lifetime stream.

The [reference scheduler](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Reference.lean) derives the
path independently from the program and placement. Reference execution
defaults to 1,000,000 steps per imported worker invocation and 10,000,000
boot steps across ranks. Exhaustion is an error. Native execution has
no interpreter fuel limit. [Combined replay](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Replay.lean)
checks the observed route, data protocol, windows and lifetimes against
that path. Use `--check-lifetime-trace FILE SIZE DIRECTORY --rejected`
for a failed preparation vote.

The native adapter uses ABI 12. The trace envelope remains version 1.
The ABI 10 capture includes a single `i64` template, normalized value
and launch policy. ABI 11 records a typed vector and the dynamic extent
mapping. Replay requires the same names and values even for a parameter
that never affects a result.
Fixed programs still use ABI 9. After checking a fixed graph and its rank
protocol, the compiler
[lowers a single return block](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Lower.lean) to the
straight-line image when all actions have a direct representation.
It restores `print` at its original position and can pass a replicated
scalar to `spawn` through its live field. A use of that scalar after
`release`, a dynamic `launch`, or a rank-local read keeps the graph.
The resulting straight-line image must pass `Program.check`.

Replay also accepts [older ABI 8 traces](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/fixtures/abi8-control)
that recorded a now-lowerable block as a graph. The first stream identifies
the image format. Every rank and stream must still match the complete
image rebuilt from source with the same launch policy, including all
expected control events for graph captures.

A [dynamic read](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/window-blocks.llo) keeps the graph. At each
visit, `flow-window` records the site, visit number, relative offset,
absolute first element and count. Replay computes these from the scalar
path and checks transfers against the concrete fragments. A bounds failure
happens after admission and cannot be replayed as a rejected launch.

Relink distributed programs for this ABI. The reader rechecks ABI 8
bitcode before execution. Versions before 8 are accepted only for offline
replay of the instructions they could encode. The [ABI 7 capture](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/fixtures/abi7),
[v0.1.1 floating example](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/fixtures/v0.1.1) and
[v0.1.0 integer example](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/fixtures/v0.1.0) exercise that boundary.
See [diagnostics](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/diagnostics.md#llvm-and-control-flow) for failure stages.
