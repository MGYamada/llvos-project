# v0.1.4 distributed language archive

> Historical design and [source snapshot](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096).
> For the current compiler, see [LLO 1 on LLVM and MPI](llo1-llvm.md).

This page describes distributed instructions. See [LLVM input and control
flow](control.md) for standalone modules, worker import, basic blocks,
linear `phi`, loop invariants and decision protocols. The
[release plan](v0.1.0.md) and [GPU memory design](distributed-gpu-memory.md)
describe the wider project.

## A first program

```llvm
system @clients = ring 2

define llo @boot() {
  %data = alloc i64 8 across all
  %left, %right = split %data at 4
  %a = launch @fill(i64 2) write %left
  %b = launch @fill(i64 5) write %right
  wait %a
  %w = borrow.window read %left on 1
  %subtotal = window.sum i64 %w
  close %w
  print i64 %subtotal
  wait %b
  %whole = merge %left, %right
  release %whole
  ret void
}
```

This prints 8 on the rank that hosts logical process 1. Moving the first
`wait %a` below the borrow is a type error. The two tasks may finish in
either order. Their loans end only at the corresponding waits. A read
window over the right slice here would require `wait %b`.

## Syntax and identity

Use one LLO instruction or brace-delimited definition header per line.
A semicolon
starts a comment. Identifiers use a leading `@` for definitions and `%` for
values, then a letter or underscore, followed by letters, digits, underscores
or dots. Identifiers are case-sensitive. Integer operands of the original
process and memory instructions are unsigned decimal
integers. Integer literals, CLI counts and ranks, placement entries, byte limits
and decimal trace fields use only ASCII digits `0` through `9`. Leading zeros
are allowed. Signs, spaces within a number and separators such as `_` are
invalid. Values of type `i64` wrap modulo 2^64. Floating-point operands use
[decimal or bit literals](#floating-point-values). LLVM scalar instructions
also accept negative integer literals and `i1` booleans. A sequence ending
with `ret void` is the simplest boot program. A graph can use `br`, `switch`,
`phi` and multiple returns, including [rank-specific paths](control.md#rank-protocols).

The optional system declaration names the single logical system. Put
protocol declarations and worker definitions before the distributed entry
`define llo @boot() {` or give it a list of typed scalar parameters.
Ordinary LLVM modules can omit this entry entirely. Supply each read-only
[boot parameter](control.md#boot-parameters) with `--llvos-arg=NAME=VALUE`.
All ranks must agree on the values. The [profile loop](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/profile.llo)
uses `@boot(i64 %N)` for an allocation and its loop bound.
[Multiple parameters](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/parameters.llo) allow independent
`i64` extents, `i1` through `i64` integer controls and `f32` or `f64` coefficients.

| Declaration | Logical nodes and default placement |
| --- | --- |
| Omitted or `system @s = flat` | One logical process per MPI rank, with the identity placement. |
| `system @s = ring %size` | A periodic ring with one node per MPI rank. |
| `system @s = ring M` | M positive logical nodes. PID i lives on rank i mod N for an MPI world of size N. |
| `system @s = grid R C` | R rows and C columns. PID `r*C+c` lives on rank `(r*C+c) mod N`. Both axes have open boundaries. |
| `system @s = grid R C periodic rows` | Wrap the row coordinate for north/south. Use `periodic cols` for west/east or `periodic both` for a torus. |

A PID is a logical process ID. A site is a compiler-allocated operation ID.
The output format is `rank=R pid=P site=S result=V`. The same sequence of
issued operations gets the same sites across placements. A graph allocates
fresh dynamic sites in execution order on every visit. Process counts, ranks and PIDs fit the
positive-size MPI C world model. Concretely, counts are at most 2^31−1
and valid indices start at zero. Rank-dependent bounds are checked at launch.

Each `(rank, PID)` produces an ordered list of `(site, result)` pairs.
`print` and a `wait` without a destination both append records. Printing
the same field twice produces two records. An integer result is unsigned
decimal. A floating result is a fixed-width bit literal such as
`result=f0x3dcccccd`. Output from different streams
can interleave freely. The [native tests](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/native.py) compare these
streams against sequential interpretation, including on the two VM guests.
This check observes stdout separately from protocol replay, which also
validates unprinted field publications.

An output write or flush failure reported to the rank aborts the job.
All CLI commands that print results flush stdout before reporting success.
A write or flush error produces a nonzero exit status. To link an input
whose name starts with a dash, give a path such as `./-demo.llo`.
When the MPI launcher forwards a pipe, a downstream file error may be
visible only to the launcher.

## Launch policy

Build once. Set these variables on every MPI rank and use the same settings
for the reference, inspection and replay commands. Linking and `--check`
ignore them. The launcher compares the complete image including the parsed
policy before creating a shared communicator. A malformed option or a
disagreement exits with status 2 before recording begins. A valid policy
that is infeasible at this size fails the preparation vote. Its lifetime
files can be checked with `--rejected`.

* `LLVOS_PLACEMENT=2,2,0,2,2` assigns PIDs 0 through 4 to World ranks.
  Supply one decimal rank per PID, in order, with no spaces. Each must be
  less than the World size. With three ranks the example leaves rank 1
  empty, places PID 0's reductions on rank 2 and sends PID 2 to rank 0.
  The PID table also drives `%rank`, field publication, message matching
  and arena packing. All ranks participate in World operations.
* `LLVOS_HOST_LIMIT_BYTES=136` limits the peak of simultaneously owned
  arena bytes in **each** MPI shared-memory domain. The same unsigned
  64-bit decimal bound applies to every domain. It is optional and can
  be combined with the independent rank-local `LLVOS_ARENA_LIMIT_BYTES`.
  Count each owned shard once, whether private or shared. With a host
  limit, all members rendezvous after each distributed arena release before they
  reuse capacity. [Rank-private storage](control.md#memory-budgets) has
  separate accounting and its release never performs MPI calls.
  A 17-word region consumes 136 bytes even when its
  ranks own 80 and 56 bytes. Two such regions need 272 bytes while both
  live and only 136 when one is released before the next allocation.
* `LLVOS_WINDOW_DISABLE=rma,shared` removes named remote Window transports
  from the supported CPU configuration. Accepted names are `rma` (ordinary
  storage), `shared` (direct peer mapping) and `messages` (including
  nonlocal accumulation). It does not change exchange or reduction support.
  Local access always wins. Automatic reads and writes use an available
  fallback as described in [Window routes](#window-routes). Infeasible
  forced remote routes and distributed additions without messages fail
  before execution.

The host budget has the same exclusions as the rank budget below.
For a supplied domain map, rank `i` names its minimum World rank `d ≤ i`
and entry `d` must name itself. Offline inspection without a map assumes
one domain.

A successful `--run-ref` checks logical placement and computes values. It
does not establish that the MPI job fits its arena budgets or can use the
requested transports. `--emit-llvm` checks host admission and transport
feasibility assuming a single shared-memory domain. The native launch
checks the actual placement and domain map, including rank-local limits.

For example, `LLVOS_HOST_LIMIT_BYTES=63 llvos --run-ref examples/memory.llo 2`
still computes 8, 14 and 72. On a two-rank job in one domain, the same
limit vetoes launch with exit 2 before any user output. The eight i64 words
need 64 bytes, so a limit of 64 admits the allocation.

The supported MPI build provides World point-to-point and collective calls,
fence RMA on ordinary memory and unified shared allocations. The mask is
an operator declaration of known restrictions. `alloc.shared` still requires
`MPI_Win_allocate_shared` and the unified model even with peer access disabled.
The runtime verifies the model on the actual allocation. MPI failures or
incompatible windows detected after execution starts take the fatal path.
Switching transports midway could duplicate a write or leave peers waiting.

## Pure workers and fields

```llvm
define i64 @seed(i64 %x) {
  %square = mul i64 %x, %x
  %result = add i64 %square, 1
  ret i64 %result
}
```

Workers return one result. `spawn` takes a unary worker. A [bulk
launch](#bulk-stencil) can also invoke an LLO worker with multiple
parameters. Argument and result types can differ. Each instruction binds a fresh register. On `i64` operands,
`add`, `sub`, `mul`, `and`, `or` and `xor` take two prior values or literals.
`eq` and `ult` compare two such operands for equality and unsigned
less-than, respectively. Both return i64 1 for true and 0 for false.
For example, `%center = eq i64 %x, 4` yields 1 only for input 4.
With a comparison result `p`, the expression `b + p * (a - b)` selects
`a` when true and `b` when false, using `sub`, `mul` and `add`.

`%half = lshr i64 %x, 1` shifts right with zero fill, dividing the
unsigned input by two and rounding down. The second operand must be a
literal from 0 through 63. Shifting by 63 extracts the high bit. The
[Life test](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/life.py) combines shifts with comparisons to evolve
a glider on a periodic grid while keeping every cell at 0 or 1.

The predefined `i64` workers are `@identity`, `@square` and `@fill`. The last
returns its argument for use in a bulk write. User identifiers do not enter
the generated distributed LLVM module. The compiler assigns numeric register
names. [Imported workers](control.md#llvm-workers) may also use basic blocks
and narrower integer operations. LLVM `icmp` yields an `i1`.

| Form | Effect |
| --- | --- |
| `%g = spawn @f(i64 ARG) on all` | Schedule one worker per logical node. A numeric PID in place of `all` selects a single instance. |
| `%v = wait %g` | Consume the token, verify membership and return the field of results. |
| `wait %g` | Consume a group or exchange token, print its results and discard them. For bulk writes this only returns the loan. |
| `%msg = iexchange i64 %v to next` | Send each value to its successor. The resulting field receives the previous neighbor's value. `prev` reverses the direction. |
| `%msg = iexchange i64 %v to north` | Shift a grid field one row north. Other grid directions are `south`, `west` and `east`. |
| `%n, %s, %w, %e = iexchange i64 %v to neighbors` | Issue four grid shifts in the listed order. Each ticket needs its own wait. |
| `%v = field.add i64 %a, %b` | Add two full fields modulo 2^64 at each logical PID, producing a new full field. |
| `%s = reduce.add i64 %v` | Sum a full field modulo 2^64. PID 0 receives the result. |
| `%s = reduce.add TYPE %v on all` | Produce a replicated field and a uniform register on every rank. TYPE is `i64`, `f32` or `f64`. |
| `print i64 %v` | Print one record per participating PID. |
| `release %v` | Retire a field that has no active loans. Owned fields also expire at return. |

ARG can be a literal, a covering field or a uniform register from the
boot graph with the worker's input type. Integer workers can also receive
`%pid`, `%nodes`, `%rank` or `%size`. The last two refer to physical
MPI coordinates. Worker arguments are copied
by value. Names are single-assignment even after release. Exchange requires
a full field and a direction supported by its layout. `next` and `prev`
are ring directions. The optional `via host` suffix is the only
supported transport qualifier. Multiple exchanges can read the same field.
All read loans must end before release.

At launch, local edges become logical copies. Remote endpoints use
MPI_Irecv and MPI_Isend. Each peer pair posts in increasing logical source
order on one thread. Global issue order separates exchanges sharing tag 0,
even at ring size two.

The native compiler shares one local PID table across all `spawn` calls
on a rank. Acyclic workers with up to 32 instructions run inline.
For imported workers the count includes phis and terminators.
Workers with loops and larger jobs use the thread pool so the main thread can make MPI
progress while waiting. Both paths copy arguments at spawn and publish
the result only at the explicit `wait`. Each rank checks its local spawn
count against its placement. Recording the process protocol also performs
a World membership sum at each spawn wait. Exchange waits always perform
this sum.

### Floating-point values

Use `f32` for IEEE binary32 and `f64` for binary64. A decimal literal can
have a sign, decimal point and signed `e` or `E` exponent. Examples include
`0.1`, `-0.0` and `1.0e-45`. Each decimal rounds directly to its declared
precision, to nearest with ties to even. A nonzero decimal that would round
to zero or infinity is an error. To specify exact bits, use `f0x` followed
by exactly 8 or 16 hexadecimal digits. Both `print` and a destination-free
`wait` emit this spelling with lowercase digits and leading zeros.

| Value | `f32` | `f64` |
| --- | --- | --- |
| `0.1` | `f0x3dcccccd` | `f0x3fb999999999999a` |
| Negative zero | `f0x80000000` | `f0x8000000000000000` |
| Smallest positive subnormal | `f0x00000001` | `f0x0000000000000001` |
| Positive infinity | `f0x7f800000` | `f0x7ff0000000000000` |
| Canonical quiet NaN | `f0x7fc00000` | `f0x7ff8000000000000` |

The argument of `spawn` must match the worker input type. Its ticket and
the result of `wait` carry the output type. The built-in coordinates
`%pid`, `%nodes`, `%rank` and `%size` are always `i64`. Use a worker for
each explicit conversion. There is no implicit promotion or conversion
from floating point to integer.

| Worker instruction | Meaning |
| --- | --- |
| `%p = uitofp i64 %x to f32` | Convert unsigned `i64` directly to `f32` or, with `to f64`, to `f64`. |
| `%d = fpext f32 %x to f64` | Widen to binary64. |
| `%s = fptrunc f64 %x to f32` | Round to binary32. |
| `%v = fadd f32 %p, 1.0` | Use `fadd`, `fsub`, `fmul` or `fdiv` for two operands of the same floating type. |
| `%r = sqrt f64 %x` | Correctly rounded square root of an `f32` or `f64`. Negative zero stays negative zero. Negative nonzero inputs produce the canonical NaN. |
| `%r = call f64 @helper(f64 %x)` | Inline a unary LLO helper with a floating input or output. Forward definitions are allowed. Recursion is rejected. |

For branches, loops and `select`, write the function and its callees as
[ordinary LLVM workers](control.md#llvm-workers) with `float` and `double`.
The translation uses `llvm.sqrt.f32` or `llvm.sqrt.f64` for square roots.

All arithmetic and conversions round at the declared precision. Signed
zeros, signed infinities and gradual underflow are supported. A worker
canonicalizes a NaN from arithmetic or conversion once at its return.
Copies, including identity workers and exchanges, preserve all bits of
the input, even a signaling NaN. Workers and fields store one 64-bit word.
An `f32` occupies its low 32 bits with the high 32 bits zero.

As in [LLVM's commutativity test](https://github.com/llvm/llvm-project/blob/llvmorg-23.1.7/llvm/include/llvm/IR/Instruction.h#L807-L812),
the two operands of a single floating addition or multiplication may be
swapped. Subtraction and division preserve operand order. Reassociation
and multiply-add contraction both change rounding points. LLO forbids
both and emits no [LLVM fast-math flags](https://llvm.org/docs/LangRef.html#fast-math-flags).

### Mixed-precision dot product

[floating.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/floating.llo) builds two `f32` fields from the
logical PID. The following worker and boot instructions multiply at each
PID and widen the rounded products before summing them.

```llvm
define f64 @widen(f32 %v) {
  %d = fpext f32 %v to f64
  ret f64 %d
}
```

```llvm
%products = field.mul f32 %xs, %ys
%first = spawn @widen(f32 %products) on all
%wide = wait %first
%dot = reduce.add f64 %wide
print f64 %dot
```

`field.add` and `field.mul` take two full fields of the same floating type.
Each creates a fresh field of that type. `iexchange` supports both precisions
with the same directions, waits and loans as `i64`. Each message carries
4 bytes for `f32` or 8 for `f64`. The receiving PID determines the position
in all subsequent operations.

Run `llvos --run-ref examples/floating.llo 3`. Only PID 0 prints the sums.

| Inputs in PID order | Products | Sum | Output |
| --- | --- | --- | --- |
| `[1,2,3,4]` and `[2,3,4,5]` | `[2,6,12,20]` | 40 | `f0x4044000000000000` |
| Same first field, second sent `to next` | `[5,4,9,16]` | 34 | `f0x4041000000000000` |

### Floating-point reduction order

`reduce.add f32` and `reduce.add f64` sum a full field with a fixed
low-bit-first butterfly. At strides `s = 1, 2, 4, ...`, pair each surviving
`j = 0, 2s, 4s, ...` with `j XOR s`, which equals `j + s`. Add in the field's
precision and keep the result at `j`. A missing partner leaves the value
untouched. Five PIDs give `((x0 + x1) + (x2 + x3)) + x4`. One PID returns
its input bits unchanged. An empty rank contributes no value.

By default only PID 0 receives the result. Append `on all` to broadcast
its exact bits after the final addition. All ranks participate, including
those with no PIDs. The new field can feed another worker, pointwise
arithmetic or an exchange. Its name also denotes a uniform register for
scalar arithmetic, comparisons, phis and launch arguments. For example,
given a full `f64` field `%v`,

```llvm
%s = reduce.add f64 %v on all
%norm = sqrt f64 %s
%done = fcmp olt f64 %norm, 0.0001
%q = field.mul f64 %v, %s
%t = iexchange f64 %s to next
%shifted = wait %t
```

The [distributed protocol](protocol.md#distributed-floating-point-sums)
fixes the tree by logical PID, so changing rank count or placement preserves
the result when the input bits at every PID stay the same. A shift can change
that order. For example, `[33554432, -33554432, 1]` in `f32` sums to 1.
Sending it `to next` gives `[1, 33554432, -33554432]`, which sums to 0.

### Grid neighbors

Use positive literal dimensions with `R*C ≤ 2^31−1` and zero-based
row-major coordinates. The directive `to neighbors` expands into four
consecutive exchanges. Names are free to vary. Their positions specify
**outgoing** directions in the fixed order north, south, west, east.
Each result reads the node one step in the opposite direction. A missing
source supplies integer zero or floating-point `+0`. A missing destination sends nothing.
Both slots stay in the plan and neither missing endpoint creates an MPI
request. Waiting in reverse order preserves these associations.

For [grid.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/grid.llo), the inputs are `[1,2,3,4,5,6]`
on a 2×3 grid. The north shift gives `[4,5,6,0,0,0]`. Its reduction,
the sum after a one-word additive Window and a worker on PID 0 each
produce 15. With `periodic rows` the north and south shifts each give
`[4,5,6,1,2,3]`. They keep distinct tickets even though they have the
same peer. A periodic axis of length one likewise has two self-copies.
An open axis of length one has two zero-filled results.

`field.add` and `field.mul` read two completed fields. They may be the same field or
have outstanding exchange readers. Both remain live after the operation.
The operation pairs values by logical PID within each rank. It issues no
MPI calls and creates an empty local result on an idle rank.

The [four-step center pulse](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/field-add.llo) uses four shifts
and three pointwise additions per step. After four steps the rows are
`[16,0,16]`, `[0,32,0]`, `[16,0,16]` with total 96. Adding
`periodic both` to the system declaration gives `[30,25,30]`,
`[25,36,25]`, `[30,25,30]` with total 256.

### Participation and routes

The executable layouts are flat systems, rings and rectangular grids.
Each logical edge uses a zero-hop copy or one direct physical hop.
General quivers, trees, hypercubes and relay execution remain future work.
The topology grants no memory rights.

A single-PID `spawn` runs one worker on the owner. At `wait`, each rank
checks its completed count against its projected membership, which is zero
on idle ranks. Only [protocol recording](protocol-traces.md) adds a World
membership all-reduce for a spawn. An exchange wait completes local
requests, releases its loan and always performs the membership all-reduce.
Neither wait is a public barrier instruction. `reduce.add` is the public
collective over a full field in World, rooted at the rank that owns PID 0. Shared-memory
communicators are internal. LLO 1 exposes no subgroup collective or
communicator-relative root.

## Distributed regions and windows

`alloc`, `alloc.shared`, `launch` and `neighbors` accept `i64`, `f32` and
`f64`. Each element occupies one 64-bit slot, with the upper 32 bits zero
for `f32`. The worker returns the output region type. For `%index`, the
worker may also take an `i64` index and return the region type. A floating
index argument converts the unsigned absolute index directly to the
declared precision, rounding once.

Use a one-word read window and `window.load` to copy a floating value to
the borrower's field, preserving signed zero and NaN payloads.
`window.sum f32` and `window.sum f64` reduce a read window in element order.
Pairs at strides 1, 2, 4 and so on start at the first element of the
window. The borrower combines complete subtrees as the fragments arrive.
The order, rounding, signed zeros and NaN rules match `reduce.add`,
regardless of placement or PID count. A singleton keeps its original bits.
Append `on all` to `window.sum` to copy that same bit pattern from the
borrower's rank to every PID. The read window still has a single borrower,
which can be any PID. For all three types, the result is also a uniform register
available on ranks with no PIDs. [Region relaxation](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/region-converge.llo)
uses the replicated residual to stop after seven steps.
Shard operations and `window.put` require integer storage. Use
[`window.add`](#cotangent-accumulation) for ordered floating contributions
and [slice kernels](slice-kernels.md) for indexed reads and per-element outputs.

An LLO worker may use `%flag = fcmp olt f64 %x, 0.0001` (also available
for `f32`). It produces an `i64` equal to 1 for ordered less-than and
0 otherwise. The two zeros compare equal and either operand being NaN
makes the comparison false. [Jacobi convergence](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/jacobi-converge.llo)
compares a replicated squared residual, sums the flags and branches on
the count. A separate iteration limit stops the loop even for a NaN residual.

LLO uses **element units** for the slice operations below. Lean converts
them to byte ranges for placement. A count is positive and at most 2^60−1.
Each allocation starts at zero and is initialized with zeros. Its logical
order follows the system's node enumeration. Distribute L elements over M
nodes with floor(L/M) elements per node and give the first L mod M owners
one extra element each. Shards owned by one physical rank are packed into
one arena in logical order. Some ranks can own zero elements.

| Form | Effect |
| --- | --- |
| `%x = alloc TYPE L across all` | Create a distributed region with ordinary host storage. L is a literal or a declared `i64` boot parameter. |
| `%x = alloc.shared TYPE L across all` | Allocate in each MPI shared-memory domain. L is a literal. |
| `%a, %b = split %x at K` | Consume the owner and create nonempty adjacent owners for [0,K) and [K,L), relative to x. |
| `%x2 = merge %a, %b` | Consume adjacent, ordered, unloaned owners of one allocation and return their union. |
| `%job = launch @f(TYPE ARG) write %a` | Run a worker at each owned element. ARG is a literal, a uniform register or `%index`, the absolute logical element index. |
| `%job = launch @k(read TYPE %a, write TYPE %b, add TYPE %c)` | [Launch a slice kernel](slice-kernels.md). Read arbitrary positions of `%a`. Write and add one value per output index. |
| `%job = launch @f(TYPE element %x) write %y` | Set each `y[i]` to `f(x[i])` using a separate, equally long input region. This reads no halo. |
| `%job = launch @f(TYPE neighbors %x) write %y` | Set each `y[i]` to `f(x[i-1] + x[i+1])`. Out-of-bounds inputs are zero. |
| `%job = launch @f(TYPE neighbors %x, TYPE %w) write %y` | Pass `w[i]` as a second argument. `%w` can be `%x` or `%y`. |
| `%job = launch @f(TYPE left %x, TYPE right %x) write %y` | Pass the adjacent words separately, using a single halo exchange. |
| `wait %job` | Complete all task spans, check coverage and return the task's loans. |
| `%v = shard.sum i64 %x` | Read each PID's part of the region or slice. Return one i64 sum per PID, including zero for an empty part. |
| `shard.fill i64 %v to %x` | Fill each PID's part of the region or slice with its own value from a live full field. |
| `%w = borrow.window RIGHT %x on PID` | Lend the range to the indicated logical process. RIGHT is `read`, `write` or `add`. |
| `%s = window.load TYPE %w` | Copy a single word from a read window into a field of the same type. |
| `%s = window.sum TYPE %w` | Sum a read window into a field belonging to its borrower. |
| `%s = window.sum TYPE %w on all` | Broadcast the borrower's sum as a full field. |
| `window.put i64 K to %w` | Fill a write window with the literal K. |
| `window.add TYPE ARG to %w` | Snapshot one `i64`, `f32` or `f64` value per contributor and queue it for each element of the additive window. |
| `close %w` | Consume this handle. The last additive handle on the allocation commits the group and returns all its loans. |
| `release %x` | Consume a complete, unloaned allocation. All allocations must be released before return. |

Both shard operations run synchronously on the owners with no remote
access. For a slice, each PID accesses only the intersection of its
original shard and that slice. A split never repartitions the storage.
An empty intersection produces zero on a sum and makes no store on a fill.
The sum wraps modulo 2^64 and can feed `iexchange` and `reduce.add`
directly. Each instruction checks the full named interval for conflicting
loans as a read or write respectively, then leaves no outstanding loan.

In [shards.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/shards.llo), each PID initializes a cell and
shifts its value to the next cell on the ring. The four new values are
3, 0, 1 and 2. Change the ring size and allocation length to 64 to run the
same instructions on 64 cells. The placement may assign several cells to
one rank and leave other ranks idle.

A borrow can narrow the interval with `from OFFSET count LENGTH` before
`on PID`. The offset is relative to the given slice. A conflicting
intersection anywhere rejects the entire borrow.

A read offset can also be a uniform `i64` register. In
[window-blocks.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/window-blocks.llo) one launch computes
65,536 square roots and a loop sums 256 successive blocks of 256 values.
The positive count stays literal. A dynamic read holds
a read loan on the entire named slice until `close`. Use `split` first to
keep a disjoint part available for writing. Before each transfer all ranks
check the offset for agreement and require `offset ≤ slice length − count`
using unsigned arithmetic. Failure ends the job with status 2 and reports
the source line, visit number, offset, count and slice length. Earlier
output may already be visible. Write and add offsets must be literals.

The [ownership theorem](ownership.md) covers every instruction boundary,
including adjacent changes to the partition. For example, split `[0,8)`
at 3 and then split `[3,8)` at relative offset 2. While a task holds
`[5,8)`, the other two pieces can merge into `[0,5)`. The old names stay
consumed. [Run this example](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/ownership.llo) to see how two
identical readers can then borrow a range across the old boundary.

### Bulk stencil

In [one Jacobi step](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/jacobi.llo), the worker receives the
sum of the two neighbors modulo 2^64. Changing the two allocation sizes
from 16 to 1000000 runs the same statements on a million words.

```llvm
%j = launch @jacobi(i64 neighbors %x) write %y
wait %j
```

The [floating example](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/jacobi-f64.llo) computes
`(1 + (x[i-1] + x[i+1])) / 2`. The neighbor addition rounds once at the
region precision, with positive zero beyond either end. The worker then
performs its own operations. Reading element 7 gives `f0x4021000000000000`
(8.5).

```llvm
%step = launch @jacobi(f64 neighbors %x) write %y
wait %step
```

A two-parameter LLO worker can also read the element at the current
index. [Heat diffusion](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/heat.llo) uses `%x` for both inputs.
A leapfrog update can use the previous time level `%w` as its second input.

```llvm
define f64 @leapfrog(f64 %neighbors, f64 %previous) {
  %value = fsub f64 %neighbors, %previous
  ret f64 %value
}
; In @boot
%j = launch @leapfrog(f64 neighbors %x, f64 %w) write %w
wait %j
```

The [two-region loop](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/leapfrog.llo) overwrites the previous
value at its own index. The range worker loads it through the output
pointer before storing the result. This uses one write loan for `%w`
and one read loan for `%x`. Writing the source of `neighbors`, `left` or
`right` is always rejected.

The [SSH chain](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/ssh.llo) uses separate neighbors and a bond
strength. The [wave step](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/wave.llo) uses both the current
element and another time level. Both run as one launch per step.

```llvm
%hop = launch @hop(f64 left %x, f64 right %x, f64 %a) write %y
wait %hop
%update = launch @step(f64 neighbors %x, f64 %x, f64 %w) write %y
wait %update
```

Use complete regions of equal length. Each declared argument type must
match its parameter and the corresponding region type. All directional
arguments share a single source with the output's element type. They
take one read loan together. Each additional region argument reads its
own element without messages, taking a read loan unless it is the output.
The loans last through the same wait. Concurrent readers of inputs are
allowed. Single-input integer `neighbors` requires at least two words.
For a singleton in the other forms both exterior neighbors are zero.

A multi-argument launch may also pass literals, `%index` and one uniform
`i64`, `f32` or `f64` register, in any parameter position. Repeated uses
of the register must have the same type. The index is absolute even
on noncontiguous placements. For example,
`launch @axpy(f64 %x, f64 %p, i64 %scale) write %y` reads two local
words and sends no halos. The worker can convert `%scale` with
`uitofp`. At least one input region must be distinct from the output.

Neighbors follow logical array order even on a ring or grid. Each pair of
adjacent nonempty shards on different ranks exchanges one word in each
direction before the local worker starts. Same-rank neighbors use local
loads. With `LLVOS_TRACE=1`, each remote endpoint reports the ticket,
boundary index and peer.

The runtime calls a compiled range worker for each plain span and for
each nonempty stencil interior. It evaluates the two edges with the scalar
worker, evaluating a one-word shard only once. Short jobs run on the calling
thread. The current bound is 64 local spans, 32 worker instructions and
4,194,304 units of local work, estimated as words times (instructions + 3).
While a spawn or exchange is pending the budget drops to 65,536 units
so the MPI thread can poll requests during a long job.
Larger jobs and all workers with loops use the pool. Both paths retain
the loans through `wait`.

### Cotangent accumulation

The three modes come from [one Lean definition](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/CoTangent/Borrow.lean).
The overlap rule is independent of which rank or backend owns the data.

| Active loan | New read | New write | New contribution |
| --- | --- | --- | --- |
| Read | Allowed | Rejected | Rejected |
| Write | Rejected | Rejected | Rejected |
| Accumulate in group g | Rejected | Rejected | Allowed only in g |

For `borrow.window add`, use `on PID` or `on all`. Each participating PID
may contribute through `window.add` using a literal, a uniform register
or a field that covers the participants. Integer windows also accept
built-in coordinates. The type must match the region. Values are copied at that instruction.
The borrower cannot read or overwrite the running total through an additive
handle. Multiple calls from the same writer count separately.

The first additive borrow opens an epoch on its allocation. Subsequent
additive windows there join it, including on overlapping subranges. Closing
one window relinquishes its handle. All affected ranges remain reserved until
the last handle in the epoch closes. Unrelated allocations and disjoint
ordinary ranges may progress independently. A new epoch gets a fresh identity.

* `i64` uses addition modulo 2^64. Each rank can combine its own
  contributions before sending a partial to each owner.
* For `f32` and `f64`, concatenate the contributions for one handle in
  instruction order. Within an instruction use ascending logical PID.
  Reduce this single sequence with the [same tree as `reduce.add`](#floating-point-reduction-order).
  Each owner adds the resulting delta to each affected element once.
  A handle with no contributions leaves the original bits untouched,
  including negative zero and NaN payloads. Apply overlapping handles
  in dynamic borrow order regardless of the order of `close`.
  A literal on an `on all` window contributes once **per PID**.

[Gradient descent](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/gradient-descent.llo) collects one derivative
per PID and uses a uniform `f64` register for the next iterate. A
[slice argument with `add` access](slice-kernels.md#ownership-and-publication)
instead supplies one distinct contribution per output index.

In [cotangent.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/cotangent.llo) the first four elements each
receive 0 + 1 + 2 + 3 + 4. The last four also receive 2. The final array is
[10,10,12,12,2,2]. Its central pair sums to 24 and its full sum is 48.
[Reading a returned window's range before commit](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/invalid/partial-cotangent.llo)
is rejected.

The transpose of copying a value to several uses sums their cotangents.
The [Lean laws](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/CoTangent/Laws.lean) derive this equation for pairings
additive in their second argument. A [placement theorem](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Borrow.lean)
proves that grouping i64 contributions by fiber preserves the global sum.
The [window protocol](window-protocol.md) proves that the receiving owner
gets each add position and PID exactly once per affected word. Try
[epochs.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/epochs.llo) for repeated values, a second epoch
and two allocations with independent commit points.
Only owners write the destination. For floating windows they reconstruct
the original leaves from unrounded payloads. At commit, a distributed
group checks the number of fragments applied by all owners before
returning its loans.

### Window routes

A qualifier after the borrower selects a route. Every same-rank fragment
uses direct access. The remaining fragments follow these rules.

| Qualifier | Remote behavior |
| --- | --- |
| Omitted, ordinary storage | Read and write use messages for up to 64 words (512 bytes) per fragment and MPI windows for larger fragments. Add uses owner messages. |
| Omitted, shared storage | Read and write use shared mappings in the same domain and messages across domains. Add uses owner messages. |
| `via local` | Reject any remote fragment during preparation. |
| `via shared` | Require shared storage and one shared-memory domain for the access. |
| `via rma` | Require ordinary storage and a read or write operation. |
| `via messages` | Use explicit host transfers. |

The size rule applies after intersecting the borrowed range with each
logical owner's shard. One borrow can therefore mix local access, messages
and RMA, even when two remote fragments live on the same rank. For ordinary
storage, disabling messages selects RMA for all remote reads and writes,
and disabling RMA selects messages. Shared storage falls back to messages
when direct mapping is unavailable. Preparation fails if no usable route
remains. Set `LLVOS_TRACE=1` to see the owner, element count and route of
each fragment. Use `via rma` or `via messages` to override the size rule.

The threshold avoids collective setup for small transfers. In a local
MPICH 5.0.3 sweep on macOS with two and four ranks, rank 1 repeatedly
borrowed, summed and closed a fragment owned by rank 0. At each power of
two from 1 to 65,536 words, messages had a lower median time across seven
batches, each timed on the slowest rank. The 64-word limit is a conservative
default for short fragments. Larger transfers may have different costs on
a network.

RMA exposes only the RMA fragments of each rank's borrowed range with
[MPI_Win_create](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report/node311.htm).
All ranks enter matching fence epochs, including zero-byte participants.
Reads and writes transfer at most 65,536 elements per chunk. The borrower
sums received chunks incrementally. A shared allocation uses
[MPI_Win_allocate_shared](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report/node313.htm),
requires the unified memory model and uses [MPI_Win_sync](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report/node333.htm)
around domain rendezvous. The protocol separates visibility, operation
completion and the lifetime of the underlying allocation.

## Stages and diagnostics

* `llvos --check FILE` checks source names, resource use and the numeric
  program. Unsupported operations and malformed uses are errors. This step
  has no MPI environment. Add `--json` for [structured diagnostics](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/diagnostics.md).
  Lean callers use [CheckedProgram](protocol.md).
* `llvos --run-ref FILE N` interprets values in logical order. It checks
  indices and treats transport qualifiers as abstract requests. Use small
  examples since the reference process holds every element.
* `llvos --emit-protocol FILE N RANK` prints the [local projection](protocol.md#inspect-a-projection)
  as JSON, including PID membership, site types, exchange endpoints,
  pairwise reduction stages, collective sites and logical memory commands.
  Physical memory routes are selected later.
* `llvos --emit-windows FILE N RANK` prints the [window projection](window-protocol.md)
  as JSON. It shows the handles, instruction indices, participants, fragment
  transfers and control obligations for that rank. The offline command
  assumes a single shared-memory domain.
* `LLVOS_PROTOCOL_TRACE=DIRECTORY` records [exchanges, waits and reductions](protocol-traces.md)
  on each rank, including receive statuses, unprinted results and PID-level
  inputs. Use a fresh private directory and check the completed run with
  `llvos --check-protocol-trace FILE N DIRECTORY`.
* `LLVOS_WINDOW_TRACE=DIRECTORY` enables [rank-local Window recording](window-traces.md).
  Use a fresh private directory. `llvos --check-window-trace FILE N DIRECTORY`
  checks the complete run using its actual domain map and the original
  program. The files include application data and are intended for small jobs.
* When both variables point to one fresh directory,
  `llvos --check-traces FILE N DIRECTORY` checks both families, common
  launch metadata and process fields used by `window.add`.
* `LLVOS_LIFETIME_TRACE=DIRECTORY` records [resource lifetimes](lifetime-traces.md)
  on each rank. Use `llvos --check-lifetime-trace FILE N DIRECTORY` for
  success. Append `--rejected` to check a coordinated preparation veto
  and cleanup. With process, Window and lifetime files in one directory,
  `llvos --check-traces FILE N DIRECTORY --lifetime` also matches the
  MPI resources against process and Window observations.
* `LLVOS_HOST_TRACE=DIRECTORY` records [host placement](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/multihost.md)
  after launch agreement. Gather all four families and use
  `llvos --check-multihost-traces FILE N DIRECTORY`. It requires at least
  two distinct kernel boots. Append `--rejected` to check a preparation veto.
  Host and lifetime files must be complete on every rank. Any enabled
  process and Window families must contain just their matching headers.
* `llvos --emit-llvm FILE N RANK` inspects one projection. The offline
  inspector assumes a single shared-memory domain. The executable discovers
  real domains with `MPI_Comm_split_type` for shared storage or host limits.
* `llvos FILE -o OUTPUT` embeds the checked image and links the launcher.
  The default output is `a.out`. Ranks compare the versioned global image
  and adapter revision before shared domain discovery, then agree on
  preparation before user code. Runtime MPI failures use the fatal abort path.
* `LLVOS_TRACE=1` writes version, allocation and fragment decisions to
  standard error. `LLVOS_ARENA_LIMIT_BYTES` optionally bounds the peak sum
  of locally owned arena bytes per rank. This is a logical storage budget.
  It excludes executable code, MPI overhead, mapped peers, fields, temporary
  buffers and allocator metadata. It cannot guarantee physical allocation.

See [the reference interpreter](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Reference.lean),
[storage projection](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Storage.lean), [LLVM generation](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Specialize.lean)
and the [native window implementation](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Memory.cpp).
