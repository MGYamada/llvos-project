# Window communication and exact owner delivery

> Historical design and [source snapshot](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096).
> For the current compiler, see [LLO 1 on LLVM and MPI](llo1-llvm.md).

A CPU window lends a logical subrange to one or more users. For each
`window.add` instruction and each participating PID, **every element in
that range receives one contribution at the final close**. Other elements
receive zero contributions from that pair. Lean proves this for the
FinSystem protocol produced during specialization.

## Inspect a run

[epochs.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/epochs.llo) has five logical writers, two
allocations and three additive epochs. The first two adds target the same
window and both supply 7. Their absolute positions in the numeric program,
6 and 7, distinguish them. Indices start at zero and include non-memory
operations. Handle IDs have a separate numbering scheme.

```sh
lake build
export PATH="$PWD/.lake/build/bin:$PATH"
llvos --emit-windows examples/epochs.llo 3 1
llvos --emit-windows examples/epochs.llo 7 6
llvos --run-ref examples/epochs.llo 3
```

| Instruction | Event | Observable additive effect |
| --- | --- | --- |
| 6, 7 | Each of five PIDs contributes 7 twice to `dx[1,6)` | Pending |
| 8, 9 | PID 4 contributes 11 to `dx[3,7)` and closes its handle | Pending |
| 10, 11 | PID 1 contributes 97 to `dy` and closes its handle | `dy = [97,97]` |
| 12, 13 | An unused handle and the last writer on `dx` close | `dx = [0,70,70,81,81,81,11]` |
| 15, 16 | A new epoch contributes `2^64 - 1` to `dx[2,5)` | `dx = [0,70,69,80,80,81,11]` |

The two printed sums are 391 and 194. At three ranks, rank 1 hosts PIDs
1 and 4. At seven ranks, rank 6 has no payload and still participates in
the window-wide calls. Its `transfers` array is empty and its `controls`
include three acknowledgements with local amount zero.

## From logical indices to owner actions

1. [Packing](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/Layout.lean) divides the region in node
   enumeration order and packs local words independently at each rank.
   An address within a region is a rank and a local i64 offset. The region
   ID distinguishes identical addresses in different allocations.
   `shards_length`, `shards_nodup` and `arena_exact` prove total extent,
   no aliasing and exact local capacity. `parts_cells` proves that expanding
   the byte-level fragments yields the original address sequence sliced
   at the requested word boundaries.
2. [Placement](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/FinSystem/Window.lean) filters each fiber by the user
   predicate. `users_partition` and `Target.pid_partition` preserve all
   selected logical users with multiplicity. Each nonempty fiber supplies
   one integer partial or its ordered floating snapshots per additive
   handle. An idle rank contributes no leaves.
3. [Window.Plan](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/Protocol.lean) carries ordered rows and
   participant ranks. The [storage compiler](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Storage.lean) uses
   those same rows, ranks and local PID selection for LLVM descriptors.
   `Plan.ordinary` proves that a read or write has a single borrower rank.
   Each row retains its logical owner and the backend chosen for that
   borrower, placement and domain map. For ordinary remote reads and writes,
   `routeFor_short` proves the [short-fragment message rule](llo.md#window-routes)
   and `routeFor_rma` proves that an available forced RMA route ignores size.
4. The [builder](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/Builder.lean) records issue positions,
   returned loans and commit steps while constructing memory commands.
   The [schedule checker](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/Epoch.lean) compares the positions
   of opens, accesses and closes with an independent scan of the numeric
   instructions. It checks the original declarations, handle IDs, access
   rights, users, interval bounds, issue order and epoch membership. A
   returned additive handle keeps its loan until the last close. Commit
   processes handles in increasing ID order.
5. [Transfers](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/Transfer.lean) have endpoints in
   `FinSystem.flat n` and an actual path. A read flows from owner to
   borrower. A write or partial sum flows to the owner. A colocated pair
   has an empty path. A remote pair uses one direct edge. Additive rows
   use owner messages whenever a remote contributor exists. The owner's
   own partial stays local even on a row marked for messages.
6. [Control obligations](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/Control.lean) include exposure,
   fenced spans, release, shared-domain synchronization and distributed
   commit acknowledgement. A fenced span represents the paired fences for
   its transfer chunks. A domain sync is local to each shared communicator.
   Acknowledgement sums the numbers of fragments applied at each owner.
   An unused additive window can have fragments and zero summands.

The launch path checks compact metadata. It never builds an address per
word or the full product of participants and fragments. `--emit-windows`
expands the transfer plan offline and emits one rank's endpoints, the
common window descriptions with local PIDs, and the control sequence.
It assumes a single shared domain, as `--emit-llvm` does. The native
launcher discovers the actual domain map.

## What the proof counts

Fix an allocation, an element and its packed address. A contribution key
is the pair `(instruction position, logical PID)`. A snapshot supplies the
raw 64-bit slot captured at that issue. Multiple uses of the same value keep
distinct keys. Source fields may be released after capture.

[Schedule.owner_exactly_once](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/Transfer.lean) counts a key
in the receiving rank's projected transfers through any instruction. The
count is one precisely when the allocation matches, the final close has
occurred, the PID is selected and the element is in the half-open interval.
In all other cases it is zero. `Schedule.provenance` and `Schedule.replay`
also exclude contributions with no originating add or no in-range logical
element. `Schedule.received_nodup` applies even to arbitrary addresses.

The independent [source specification](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/Source.lean)
`logicalKeys` takes just the program, logical PID list, region and index.
It scans accesses in instruction order and resolves each add's borrow
declaration. It does not consult the schedule, placement, partial sums or
physical addresses. `Schedule.source_delivery` proves a permutation of
these keys at the owner after the program's last operation. Permutation
preserves both identity and multiplicity. Duplicating site 6 while losing
site 7 in the example would preserve the total value and all fragment
counts, yet violate this theorem.

For integers, [Plan.increment_eq](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/Commit.lean) connects running sums to
the shared [CoTangent regrouping law](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/CoTangent/Laws.lean).
`Schedule.source_value` proves that applying the local and owner folds to
an initial word gives the initial value plus the direct source sum modulo
`2^64`. This describes the **additive effect**. Simulating unrelated writes,
worker execution or frees requires the rest of the memory semantics.
`Schedule.placement_invariant` compares two checked placements, even with
different rank counts, given the same PID multiset, initial word and
snapshots. Arguments such as `%rank` can change the snapshots.

Floating addition has a different contract. The owner reconstructs the
ordered leaves by issue position, then logical PID. The [native replay
model](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/Replay.lean) evaluates the same low-bit-first
butterfly used by `reduce.add`. An empty handle leaves the owner word
unchanged. For a nonempty handle, the owner adds the rounded tree root
to each word once, in the region precision. Overlapping handles are
applied in increasing dynamic borrow order.

[`Covers.floating_update` and `Covers.floating_placement`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/Evidence.lean)
connect accepted observations to that tree. For the same ordered issues,
logical PIDs, snapshot bits, element type and prior bits, they establish
equal delta and result bits across placements and rank counts. A
permutation alone would preserve multiplicities but could change the
floating result. The arithmetic theorem concerns observed updates.
It does not prove that a particular MPI implementation delivers them.

## Checking a family in Lean

`LLVOS.specialize_certified` connects successful specialization to a
schedule over the exact checked instruction array and the placement returned
by `Protocol.bind`. [Schedule.accepts](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/Projection.lean)
checks an independent family against the complete typed projections. For
an accepted family, `accepted_fifo` proves matching ordered peer messages,
`accepted_agreement` proves control order and `accepted_delivery` proves
the source multiset equality from the owner's projection alone.

```lean
import LLVOS
open LLVOS

def inspectWindows (source : String) : Except String (Bool × Bool) := do
  let p ← compile source
  let plan ← Protocol.bind p 7
  let (_, s) ← Storage.commands p plan.transport
  let skipIdle := fun r : Fin 7 =>
    if r.val == 6 then Window.Projection.mk [] [] else s.project r
  return (s.accepts s.project, s.accepts skipIdle)
```

For `epochs.llo` the result is `(true, false)`. See the
[Lean tests](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/Tests.lean), [native oracle](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/native.py) and
[axiom audit](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/proofs/Audit.lean). The oracle computes owners independently,
compares projections and LLVM argument tables, and reads individual elements
back from the MPI executable.

## Checking a native run

[Capture a run and check it with Lean](window-traces.md). The checker
uses the actual shared-domain map, expands the MPI chunks, compares
exact values with the sequential interpreter and independently checks
both endpoint projections. `Delivered.keys` reconstructs the receiving
projection from the owner's MPI and local partials and the source
snapshots. `Verified.owner_sum` relates those partials to the recorded
updates. [`CheckedTrace.refines`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/VerifyTrace.lean)
specializes the source statement to each word of an accepted run.

## Boundary

The theorems cover admitted Lean schedules for straight-line CPU LLO and
the [direct placement model](protocol.md). They describe successful
protocol execution. The native fragment count is a completion check.
The exact delivery proof depends on the keyed protocol and source coverage.

Acceptance is a statement about decoded observations. It relies on faithful
capture, parsing and checker execution. It leaves open whether every valid
input can be scheduled and whether all executions of the adapter satisfy
the protocol. LLVM emission, ORC, the ABI, physical visibility, progress,
fault handling and MPI execution remain trusted. The [two-VM tests](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/multihost.md)
exercise inter-host MPI and intra-host shared access in one run. They
cover CPU memory on two kernels hosted by one physical machine.
