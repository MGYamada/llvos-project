# Ownership at every LLO instruction boundary

> Historical design and [source snapshot](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096).
> For the current compiler, see [LLO 1 on LLVM and MPI](llo1-llvm.md).

## Control flow and transfers

The [boot graph](control.md#linear-joins-and-loops) has one entry
environment per block. A branch transfers ownership on its chosen edge.
The verifier compares *all* incoming environments before accepting the
graph, including loop back edges. It never derives a loan invariant by
unrolling a particular number of iterations.

* [`Names.transport`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Names.lean) preserves the partition
  into named owners, backing and compatibility under a checked renaming
  and its inverse. `Names.Prefix.step` uses the original source verifier.
  `Prefix.safe` and `Prefix.unique` cover finite prefixes built from those
  steps and checked edges, including name-only split and merge operations.
* [`coverage`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Check.lean) connects every numeric block
  in the admitted graph to the successful check of that block and all
  its outgoing transfers. [`Checked.transfer`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Linear.lean)
  gives distinct inputs and destinations, the same task state and a
  permutation of the outstanding loan tickets. `Checked.same_header`
  relates two incoming edges. `Checked.exit` requires a closed lifecycle,
  no outstanding slot and no remaining private allocation.
* [`linear_prefix`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Linear.lean) applies to every finite
  sequence accepted by the numeric resource checker. The interpreter
  produces a checked sequence with fresh dynamic sites on a completed run.
  `Reference.Run.linear` covers every cut of that sequence and
  `Reference.Run.returned` establishes an empty region map and no loans.
  The [rank projection and receipt proofs](control.md#rank-protocols)
  handle the separate right to execute the next communication.

These are statements about the Lean models and their checks. The native
implementation is tested by comparing its results with the interpreter
and [replaying observed operations](control.md#inspection-and-replay).

## Straight-line programs

The CLI admits every `@boot` through the [graph verifier](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Verify.lean).
It uses `Verify.step` for resource instructions and `Check.step` for their
numeric operations. [Single-block lowering](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Lower.lean)
produces a `Program` that must pass the original numeric checker.
The pure Lean API `LLVOS.compile` retains its original straight-line
domain and theorem statements. [Regression tests](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/Tests.lean) compare
its encoded images with the CLI's images and inspect the ownership cuts
for the lowered ownership and stencil examples.

[`LLVOS.Ownership.compile_ownership`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Ownership.lean) proves the
R2 property for the straight-line CPU language. Its only premise is
`LLVOS.compile text = .ok p`. It returns the parsed source and, for **every**
decomposition `src.boot = pre ++ post`, a state of the actual source
verifier and a state of the numeric checker satisfying `Preserved`. This
includes the empty prefix, either side of every `split` and `merge`, and
the full boot sequence before shutdown.

For each word of every live allocation there is **exactly one owning
source name**. An owner remains responsible for a range while lending it.
Overlapping loans under different names are legal only for two readers or
two contributors in the same accumulation group. A writer excludes every
other loan on its range. Disjoint ranges remain independently usable.

The [source checker](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Verify.lean) keeps consumed names in a
`Std.TreeMap` so it can reject rebinding. A separate list indexes the
outstanding range loans. `Environment.active_of_loan` proves that the
list covers every binding with a loan, including a returned contribution
whose epoch is still open. The list has no duplicates. Settling an epoch
visits only these entries. [`lookup_settle`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Ownership/Close.lean)
proves the resulting lookup for any name. Modification timestamps preserve
the order of diagnostics independently of the map's key order.

The [numeric checker](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Checked.lean) indexes the live loans by
site number alongside its slot array. `Check.Env.compatible_iff` relates
the indexed check to compatibility with every loan in the array. The
[numeric settlement proof](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Ownership/Numeric.lean) accounts for
both the updated slots and the remaining tickets.

## Reading a proof at one cut

This example uses a line count. It also works when `n` exceeds the boot
length, in which case `take` selects the whole sequence.

```lean
import LLVOS.Ownership
open LLVOS LLVOS.Ownership

example {text : String} {p : CheckedProgram} {src : Parser.Source}
    (ok : compile text = .ok p) (parsed : Parser.parse text = .ok src) (n : Nat) :
    ∃ s, Verify.run src Verify.initial (src.boot.take n) = .ok s ∧
      ∀ {r d i}, heap s r = some d → i < d.1 →
        ∃ a, Owns s.context a r i ∧ ∀ b, Owns s.context b r i → b = a := by
  obtain ⟨s, _, h⟩ := compile_ownership_at ok parsed n
  exact ⟨s, h.source.reached, h.source.safe.exactly_one⟩
```

`h.source.safe` gives the logical invariant. `h.numeric.replay` gives the
corresponding run of `Check.run` on the emitted prefix. `h.exactly_one`
takes its live extent from the numeric slot table. `h.exclusive` concludes
that a writer and any overlapping borrower have the same name.
`h.tickets` relates the two checkers by ticket ID, status and range.

## What the induction counts

[`Verify.run`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Verify.lean) drives compilation. Each step resolves
one parsed line and executes a checked transition on the context and output
code. A bulk launch expands into consecutive read reservations followed
by a write task. The directional inputs share one reservation. Every
additional local region takes its own read reservation, except that the
old output element is accessed under the write loan. The matching `wait`
joins the task and returns its reads in reverse order. Each expansion
retains the original line number. A partition change
emits zero operations. Every other step emits one.
The proof folds just `alloc` and `free` over the emitted code to obtain a
separate allocation table `heap`. Dropping all owner names for a live
allocation would therefore violate coverage even if no alias remained.

The [invariant](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Ownership/Basic.lean) records allocation length and
the shared-storage flag. All owners are nonempty half-open ranges inside
their allocation. The name table has no duplicate keys. Every pending task,
stencil input, open Window and uncommitted return has a loan contained
in a single live owner. Distinct loans satisfy [the CoTangent rule](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/CoTangent/Borrow.lean).

| Transition | Preservation argument |
| --- | --- |
| [Allocation and free](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Ownership/Allocation.lean) | A fresh site starts with one complete owner. Only the complete, unloaned interval can be freed. |
| [Split and merge](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Ownership/Partition.lean) | For each logical word, transport its owner name forward and recover the old name from any new owner. A word at the cut goes right. Merge accepts any ordered adjacent pair from the same allocation. The availability check prevents changing a loan's backing owner. |
| [Task and wait](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Ownership/Action.lean) | A task holds a write loan. Waiting on another ticket cannot return it. |
| [Window close](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Ownership/Close.lean) | A non-final additive close replaces the handle with a returned loan of the same ID, range and group. Only the last open handle of that group can settle it. |
| [All source instructions](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Ownership/Step.lean) | `execute_preserves` covers every instruction. [`step_safe` and `run_safe`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Ownership/Prefix.lean) lift this to parsed lines and arbitrary successful runs. |

[`Retained` and `Discharge`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Ownership/Effect.lean) constrain
changes to protected bindings between adjacent states. [Interval lemmas](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Ownership/Interval.lean)
derive `task_until_wait`, `stencil_until_wait`, `window_until_close` and
`returned_until_last` across intervening work. The more general
`stencil_read_until_wait` applies separately to each input read and its
write ticket. All loans remain live until the wait on this task, even
when another task reads the same input. [`partition_retired` and `after_free`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Ownership/Retire.lean)
exclude reuse of consumed input names and access to released storage.
`allocation_ids` proves strict increase even across frees. A site therefore
identifies a generation within a run. Reusing sites would require a new
argument. `verify_end` proves that no region owners or loans remain on
either side at successful termination.

## Erasure and placement

There are two directions to check.

* From a source cut, [`Aligned.tickets`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Ownership/Erasure.lean)
  proves a [bijection](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Ownership/Tickets.lean) between all outstanding
  named loans and numeric sites. Two identical read loans still have distinct
  tickets. `Aligned.reserve_iff` proves that for **any** proposed slice and
  right, numeric reservation succeeds exactly when the slice is live and
  in bounds with matching metadata and the source conflict check succeeds.
  Source instructions also require a named parent covering the slice.
* From a numeric cut, `verify_numeric_prefix` recovers a source cut.
  `compile_rank_prefix` uses [`Protocol.erase_project`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Protocol.lean)
  to do the same for any prefix of a successfully bound rank plan. Several
  source cuts can correspond to the same rank prefix.

For a [checked numeric image](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Checked.lean) built independently of
source, [`Numeric.checked_prefix`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Ownership/NumericStep.lean)
proves live extent agreement, bounds and loan exclusion. `Numeric.checked_at`
also gives the preconditions of the selected memory operation, including
the correct open mode for `sum`, `put` and `add`. Reconstructing a particular
named partition from such an image would be ambiguous.

`Safe.byte_owner` and `Safe.byte_overlap` apply at any byte inside a 64-bit storage slot.
For any nonempty FinSystem and placement into MPI ranks,
[`Safe.placed`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Ownership/Placement.lean) gives an in-bounds
rank and word offset with exactly one source owner. A physical cell is
identified by **allocation ID, rank and offset**. `Safe.cell_overlap` and
`Numeric.Sound.cell_overlap` transport the same overlap rule through
[CPU packing](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/Layout.lean), even with colocated PIDs.

The proof concerns the Lean verifier, numeric transitions, rank projections
and mathematical storage layout. The C++ implementation, LLVM execution
and MPI progress remain outside this proof. [Window replay](window-traces.md)
and [lifetime checks](lifetime-traces.md) test observed native executions
against their respective models.

## Subdividing a launch

The [device model](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Device/Ownership.lean) starts with a
checked loan. `Frontier.sub` restricts every descendant to the original
bytes and rights, including nested splits. `Frontier.pairwise` and
`Frontier.cross` preserve compatibility within a split and across
independent loans. `Frontier.owner` uses `Safe.byte_owner` to identify
the unique source owner of any byte covered by an active descendant.
`Frontier.suspend` rules out concurrent use of a parent write loan.

`expand_parts` relates packed rows from [Storage](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Storage.lean)
to the Window layout. `Lane.exact` and `Lane.placed` account for a
nonzero logical start and an incomplete final group. Inactive lanes
hold no rights in the model. For a single pending event, `restored`
returns the original loan once after a successful
[completion check](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Device/Contract.lean).

The [offline plan and replay](device-codegen.md#plans-and-event-replay)
check all events associated with a wait. The model assumes truthful
completion reports. It gives no evidence of execution on hardware.

## Regression example

[`ownership.llo`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/ownership.llo) splits eight words at 3 and
then at absolute offset 5. While the tail task still holds `[5,8)`, the
first two slices merge into `[0,5)`. Two readers share `[2,5)`. The first
sum is 20. The program later closes one additive handle and commits a
separate allocation before finishing the original epoch. The final sum
is 82.

```sh
lake build
lake test
.lake/build/bin/llvos --run-ref examples/ownership.llo 3
(cd proofs && lake build && python3 -B check_axioms.py)
```

The [R1 proof job](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/ci.md#proofs) checks the same declarations from a
fresh checkout. [Lean tests](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/Tests.lean) inspect every cut of the example and reject
premature reuse. They also compare two distinct partition histories with
byte-identical numeric images. The [MPI suite](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/native.py) runs
the example at 1, 2, 3 and 7 ranks, including ranks with empty fibers.

## Replay the proof terms

After `lake build`, `lake env leanchecker --fresh LLVOS.Ownership` replays
the module and its dependencies in an empty kernel environment. For an
independent check, export the R2 declarations in the [audit](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/proofs/Audit.lean)
along with their transitive dependencies. Using the exchange format also
works when the bundled `lean4lean` cannot read the compiler's `.olean` files.

```sh
mkdir -p build/ownership
awk '$1 == "#print" && $2 == "axioms" && $3 ~ /^LLVOS[.]Ownership[.]/ {print $3}' \
  proofs/Audit.lean | xargs lake env leanexport LLVOS.Ownership -- > build/ownership/proofs.ndjson
lake env leanchecker --from-export build/ownership/proofs.ndjson
lake env lean4lean --import build/ownership/proofs.ndjson
```

The R2 export covers 65 audited theorems. Its only axiom declarations are
`propext`, `Classical.choice` and `Quot.sound`. The export is a local
verification artifact and is never embedded in an LLO image.
