# Checked programs and communication on FinSystem

> Historical design and [source snapshot](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096).
> For the current compiler, see [LLO 1 on LLVM and MPI](llo1-llvm.md).

The CPU compiler checks a symbolic program once before linking and repeats
the numeric checks when reading the embedded image. MPI supplies the world
size at launch. Only then can LLVOS bind a concrete logical system and
project the program to each physical rank.

For [control graphs](control.md#rank-protocols), a decision also has
an owner and a set of receiving ranks. The compiler verifies the local
routes against those declarations, including ranks with an empty PID
fiber. The examples below describe the data operations in a sequential
program or on a selected path through a graph.

## Inspect a projection

[protocol.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/protocol.llo) places seven logical processes on a
ring. Each sends two fields in the same direction, waits for the second
exchange first and reduces both fields. The sums are 21 and 721.

```sh
lake build
export PATH="$PWD/.lake/build/bin:$PATH"
llvos --check examples/protocol.llo
llvos --emit-protocol examples/protocol.llo 2 0
llvos --emit-protocol examples/protocol.llo 8 7
llvos --run-ref examples/protocol.llo 2
```

The JSON describes one rank. The ordered `steps` include the global spawn
and completion instructions. Only PIDs in the local fiber execute a spawn,
subject to its target. Each exchange lists local endpoints. A null peer
means local delivery. The source and destination PIDs remain meaningful.

| World size | Rank | Local PIDs | Obligations |
| --- | --- | --- | --- |
| 2 | 0 | 0, 2, 4, 6 | Deliver 6 → 0 locally and send from 0, 2, 4 to rank 1 at both exchange sites. |
| 2 | 1 | 1, 3, 5 | Receive from 0, 2, 4 and send from 1, 3, 5 to rank 0 at both sites. |
| 8 | 7 | None | Enter the same four completion checks and two reductions with zero local contributions. |

## Three boundaries

### Static admission

[Program](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/IR.lean) is serializable, structurally typed data.
[CheckedProgram](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Checked.lean) holds the numeric program, evidence
that `Check.validate` succeeded and a proof that its abstract lifecycle
ends in `World.closed`. The checker enforces fresh consecutive sites,
defined worker registers, field membership, matching tickets, live storage,
range loans, accumulation epoch identities, last-close commit and teardown.
The source [verifier](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Verify.lean) additionally handles names,
lexical SSA and the split and merge operations erased from the image.
The [ownership proof](ownership.md) relates every source prefix to the
numeric checker and recovers a source prefix at every rank-plan boundary.

Use `LLVOS.parseInput` for the full language including [control flow](control.md).
Use `LLVOS.compile` for straight-line LLO, `Program.check` for constructed IR and
`CheckedProgram.decode` for an embedded straight-line image. Each checks
the numeric IR. The straight-line interpreter, specializer and LLVM emitter require a
`CheckedProgram`. The raw `Program.decode` function is for data inspection.
The versioned image stores the numeric IR without Lean proof terms.
[Scalar validation](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Types.lean) checks the worker registers,
input and result types, and the high bits of `f32` literals. It reserves
the result type of each ticket at issue time. Waiting out of order
preserves site types. A typed region's allocation, views, workers and
one-word loads must agree. Additive windows and shard operations require
`i64`.

### Logical protocol and physical placement

`Protocol.bind p n` checks launch bounds and returns a plan indexed by
`Protocol.system n p.program.layout`. Each [FinSystem port](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/FinSystem/Port.lean)
has two partial functions, `target` and `source`. Each defined target has
an edge witness. PID x sends to y exactly when y receives from x. A
[permutation exchange](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/FinSystem/Protocol.lean) embeds as a port with
all endpoints present. Each grid direction lifts one axis of the box
product. An open boundary can remove a send, a receive or both.

`to neighbors` expands in north, south, west, east order. The four
instructions have distinct tickets even for identical peers or self-loops.
`llvos --emit-protocol examples/grid.llo 3 0` shows the optional logical
endpoints as a PID or `null`. An absent peer rank with a present source
means a local copy. An absent source supplies zero. A missing destination
produces no send. [Grid semantics](llo.md#grid-neighbors) also specify the
result and the limits of participation.

[LLVOS.Protocol](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Protocol.lean) interprets this global sequence
through a placement into `flat n`. A `Direct` placement carries an injective
PID numbering and evidence that each path has at most one edge. Built-in
placements supply these proofs without enumerating Flat edges. The optional
`Direct.check` tests supplied placements and rejects relay routes.
`Program.checkLaunch` validates a complete optional [PID table](llo.md#launch-policy).
The interpreter and `Direct.byPid` consume the same rank lookup. Projection
derives the root of a sum from the physical location of PID 0.
Default Flat jobs have identity fibers. Rings and row-major grids have
cyclic inverse fibers.
An explicit table is indexed in one pass. `Placement.buckets_eq` proves
that each bucket equals the logical node list filtered by rank, in order.

`Plan.project` creates a rank's local PIDs, site types, exchange channels,
completion sites, reduction roots, floating-point pair tables and logical
memory commands. [LLVM lowering](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Specialize.lean)
consumes this projection. [Storage planning](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Storage.lean) resolves
the [window protocol](window-protocol.md), checks a compact schedule and
emits the physical descriptors. Inspect that stage separately with
`llvos --emit-windows examples/epochs.llo 3 1`.

The following Lean example checks the whole family offline. It deliberately
removes all instructions from rank 7. The executable only materializes its
own rank's projection.

```lean
import LLVOS
open LLVOS

def compareFamilies (source : String) : Except String (Bool × Bool) := do
  let p ← compile source
  let plan ← Protocol.bind p 8
  let missing := fun r : Fin 8 =>
    if r.val == 7 then { plan.project r with steps := [] } else plan.project r
  return (plan.accepts plan.project, plan.accepts missing)
```

For `protocol.llo` the result is `(true, false)`. Rank 7 has an empty fiber
and must still join the World calls. The candidate family has type
`Fin n → Protocol.Projection`. Acceptance requires
exact equality at every rank. This detects swapped inputs, repeated PIDs,
dropped operations and even a common deviation on all ranks. It deliberately
fixes the canonical scheduling order.

### Native agreement

Every rank using this [launcher](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Launch.cpp) first agrees on MPI
5.0 and the required thread support. Before any image-dependent communicator
split, rank 0 broadcasts an adapter revision, shared-storage and capture
flags, the image length and the global image in bounded chunks. Each rank compares all
bytes against its own image after applying the launch policy. A mismatch causes coordinated exit
with status 2 before user code. Ranks still check readiness after local ORC
preparation. All participants must speak the same startup protocol.
Revision 10 binds [boot parameters](control.md#boot-parameters) locally
on every rank. With broadcast, an initial vote covers transfer of the
unbound template. Agreement on the complete binding and policy precedes
shared communicator discovery. Revision 9 introduced collective bounds
checks for dynamic reads and local input pointers for compiled bulk workers.
Rebuild the compiler and
runtime together and relink distributed programs. The JIT splits long entry points into
ordered functions of at most 512 projected steps. The same callback table
and runtime state pass through every part. The optimization pipeline inlines
the scalar worker into range loops and enables target-specific vectorization.
JIT callbacks receive the scalar code where needed, with `0` for `i64`,
`1` for `f32` and `2` for `f64`. A scalar spawn worker receives and returns one 64-bit word. A floating result in a field has the same bits as the worker
result. Each arithmetic instruction rounds separately.
Each exchange carries the direction and one five-word row per local PID
in the order PID, source PID, destination PID, receive rank, send rank.
An absent endpoint or remote rank is encoded as the all-ones i64 word.
When [process](protocol-traces.md), [Window](window-traces.md),
[lifetime](lifetime-traces.md) or [host](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/multihost.md) recording is enabled,
ranks agree on a common run identifier before user code.

With `reduce.add … on all`, the ordinary reduction publishes a temporary
at PID 0. With `window.sum … on all`, the temporary belongs to the
borrowing PID. Its owner broadcasts the result with `MPI_Bcast` on World
using `MPI_UINT32_T` for `f32` and `MPI_UINT64_T` otherwise. The adapter
copies the bits to each member of its local PID table and releases the
temporary. [CheckedTrace.broadcast](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Protocol/VerifyTrace.lean)
checks the logical root and relates each publication to the source bits.
Combined replay checks the window result against the concrete read.

The [adapter](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Runtime.cpp) uses World tag 0 and one unsigned
element per shift message, `MPI_UINT32_T` for `f32` and `MPI_UINT64_T` for
`f64` and `i64`. Both ends post in increasing logical source
order within an exchange. The global issue order distinguishes exchanges
sharing a tag. Each rank checks spawn joins against its local PID count
for the target. Exchange joins and recorded spawn joins also sum the counts
over World. Each membership sum and integer reduction contributes one unsigned
64-bit value per physical rank. The projection supplies the owner rank of
PID 0 for reduction.

### Distributed floating-point sums

[MPI 5.0](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report/node132.htm)
permits `MPI_Reduce` to reorder additions. LLO fixes the
[binary tree](llo.md#floating-point-reduction-order) by logical PID.
`llvos --emit-protocol examples/floating.llo 3 1` shows the local
`rounds` shared by all floating reductions on rank 1. Each entry lists
the two surviving PIDs and the physical ranks that own them.

At stride `s`, the survivor at `j` represents the prescribed subtree on
`[j, min(j+s, M))` for `M` logical PIDs. When the right child exists and
is remote, its owner sends one word of the field's width to the left
owner on World tag 4. Each rank posts receives first, then sends, in
increasing left PID order. It completes its requests with `MPI_Waitall`
before consuming incoming bits or reusing the buffers. Colocated pairs
are added locally. The next stride doubles. Only the owner of PID 0
publishes a result. No global barrier or collection of all leaves is
needed. Idle ranks have empty rows for all stages.

With eight PIDs placed on ranks `[0,0,1,1,2,2,3,3]`, the four first
additions are local. At stride 2, rank 1 sends to rank 0 and rank 3 sends
to rank 2. At stride 4, rank 2 sends to rank 0. A prior exchange may
remain outstanding while these stages run. Its tag and buffers are separate.

## Proof scope

| Lean theorem | Property |
| --- | --- |
| `CheckedProgram.recheck` | Rechecking the contained program returns the same checked value. |
| `CheckedProgram.typed` | Static admission produces a successful site type reconstruction. |
| `Ownership.compile_ownership` | Every source prefix has an exact ownership partition, compatible loans and a matching numeric replay. |
| `Ownership.compile_rank_prefix` | Each projected rank prefix of a compiled and bound program comes from a source cut satisfying the invariant. |
| `Ownership.Numeric.checked_prefix` | Numeric validation alone gives allocation agreement, bounded loans and exclusion at every numeric cut. |
| `FinSystem.Port.sources`, `filled`, `peer_fifo` | Active senders appear once. Filling missing slots preserves the active values with padding. Ordered peer queues agree for arbitrary placements. |
| `Direct.route_eq`, `endpoints`, `channel_fifo` | Endpoint-based delivery respects the selected short path. Projected rows agree on peers and logical sources. |
| `Plan.partition`, `unique_pids` | All fibers together contain every logical PID exactly once. |
| `Plan.fifo`, `accepted_fifo` | The full ordered sequences of exchange ticket, input, direction and source match between distinct ranks, including overlapping exchanges. |
| `Plan.agreement`, `accepted_agreement` | World joins, integer reductions, broadcasts and logical memory operations occur in the same order on every rank. |
| `erase_project`, `accepted_shutdown` | Erasing routing metadata recovers the original numeric instructions. Accepted projections retain the closed abstract lifecycle. |
| `exchange_bind`, `CheckedTrace.exchange`, `active_count` | The selected port determines the active senders. Each PID gets exactly one local copy, completed receive or boundary zero. |
| `Aligned.fifo`, `Aligned.delivery`, `Aligned.agreement` | Observed requests agree with the projected queues and World order. All completed packets, including their payloads, match the sends. |
| `CheckedTrace.wait`, `CheckedTrace.reduce` | Recorded memberships and partials cover the intended PIDs. The owner of PID zero publishes the root sum. |
| `CheckedTrace.broadcast` | Every PID receives the exact observed root bits. |
| `CheckedTrace.exchange_reduce`, `exchangeValues_full` | Reduction uses every active source once and pads absent slots with zeros. Total ports preserve the entire input multiset and its modular sum. |
| `Butterfly.leaves_interval`, `leaves_once`, `Execution.pair`, `Execution.carry` | Each ordered subtree contains each of its leaves once. Paired and unpaired survivors have the specified values for an arbitrary binary operation. |
| `Aligned.fpStatuses`, `fpReceiveFits`, `exchangeReceiveFits` | Packet headers agree across peers and received words fit their checked widths. |
| `CheckedTrace.fpField`, `fpReduce`, `fpReduce_eq` | Observed pointwise arithmetic, each floating addition and the single root agree with the tree. Equal PID-indexed inputs at the same precision give equal output bits across placements. |

See the [axiom audit](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/proofs/Audit.lean), [Lean tests](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/Tests.lean) and
[MPI tests](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/native.py). The latter compare JSON projections and LLVM
tables with independent expected endpoints and launch deliberately mismatched
images. [Replay a captured execution](protocol-traces.md) to obtain these
statements for a particular family of rank streams. The
[PMPI fixture](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/protocol_profile.py) compares the runtime records
with the MPI call arguments and completed data at the profiling interface.

The [window proofs](window-protocol.md#what-the-proof-counts) extend this
model to physical intervals, ordered fragment transfers, window-wide
obligations and exact owner application of additive contributions. The
[native checker](window-traces.md#lean-evidence) connects accepted rank
observations to these projections and to the original program. The
parser, serialization, LLVM emitter, JIT, native adapter and MPI progress
remain trusted. The tree proofs assume the supplied binary operation.
[Bit-pattern tests](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/floating.py) check the Lean and native
floating primitives against independent expectations. Refinement of native memory visibility and full program
behavior, general communicator subgroups, relay execution and deadlock
freedom remain open.
