# Checking lifetimes from MPI initialization to shutdown

> Historical design and [source snapshot](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096).
> For the current compiler, see [LLO 1 on LLVM and MPI](llo1-llvm.md).

A matching output can hide an early buffer release or an unclosed epoch.
The lifetime checker follows resources by identity on each physical rank.
For a successful job, it checks the observed operations against the
FinSystem projection and the Window schedule. It also checks what was
still alive when the initializing thread entered `MPI_Finalize`.

## Capture a successful job

Follow the [native build instructions](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/README.md#build-the-native-compiler-and-runtime)
and **relink the program** for adapter ABI 12. Repeat the same
[boot arguments](toolchain.md#binding-a-boot-parameter) for ABI 10 and 11
captures, including preparation vetoes. Replay accepts complete fixed
integer captures from versions 9, 8, 7, 6 and 5, the version 4 subset, and the version 3
subset for Flat and ring jobs. Floating fields require at least version 6.
Floating regions and `reduce.add … on all` require at least version 7.
[Control graphs](control.md#inspection-and-replay) require at least version 8.
Use the combined check to correlate private allocations, branch choices and
receipts with the distributed lifetimes. The
image version determines the [Window schedule](window-traces.md) and its
RMA resource lifetimes. Use a fresh private directory visible to the ranks.
The files contain the full checked image and the shared-domain map.

```sh
llvos examples/lifetime.llo -o build/lifetime
trace=$(mktemp -d)
LLVOS_LIFETIME_TRACE="$trace" mpirun -np 3 ./build/lifetime
llvos --check-lifetime-trace examples/lifetime.llo 3 "$trace"
lake env lean --run examples/InspectLifetime.lean "$trace"
```

The [example](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/lifetime.llo) lends one field to two concurrent
ring exchanges. A worker fills a shared allocation while requests are
pending. Two overlapping additive windows return at different instructions.
An RMA read observes the final sum. On one shared-memory domain the
three-rank run prints 45 and 120 and the checker reports

```text
verified success on 3 ranks, 249 events, 106 resources, 20 requests, 3 finalizations
```

The resource total counts acquisitions, including each individual MPI
request slot and each RMA fence epoch. The 20 request slots represent
ten sends and ten receives. Colocated copies need a read loan and no
request. The [Lean inspection example](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/InspectLifetime.lean)
shows the actual completion steps and the final inventory on each rank.
The five reader counts `[1, 2, 1, 0, 0]` follow the two loans, their
returns in reverse ticket order and the eventual drop of the owned field.

## Cross-check communication and lifetimes

For small runs, capture these three streams together. The process and Window
checks evaluate reference values. Lifetime replay alone does not evaluate
the workers or materialize the logical arrays.

```sh
all=$(mktemp -d)
LLVOS_LIFETIME_TRACE="$all" LLVOS_PROTOCOL_TRACE="$all" LLVOS_WINDOW_TRACE="$all" \
  mpirun -np 3 ./build/lifetime
llvos --check-traces examples/lifetime.llo 3 "$all" --lifetime
```

```text
verified both protocols and lifetimes on 3 ranks, 6 completed request batches
```

The [combined checker](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Lifetime/Combined.lean) first runs the
[process and Window checks](protocol-traces.md#combine-with-window-recording).
It requires a common launch ID, image, rank count and domain map.
`FullRun.samePlan` and `FullRun.sameSchedule` identify the FinSystem plan
and dependent Window schedule. `ResourceLinks` relates, for each rank,

* Exchange sources, ordered send and receive posts, peers and waits.
* The multiset of `(ticket, request count)` consumed by waits and the
  multiset retired by MPI. Their orders can differ.
* For each floating reduction, the stride, receive and send counts,
  request slots, peers and completed batch for each stage.
* Window opens, shared synchronization points, RMA creations, fence
  pairs, frees, owner acknowledgements and logical closes.

The `fp-field` event records both source sites, the type and the operation
(0 for add, 1 for multiply). A reduction starts with `fp-begin` (input
and type). At each `fp-stage` (stride, receives, sends), `fp-request`
records the stride, slot, direction (0 receive, 1 send) and peer. A
nonempty batch produces `fp-retired` with stride, count and number of null
requests. Every stage closes with `fp-end` and its stride. The final
`field` count is one on the root rank and zero elsewhere.

`Safe.fpPost` and `Safe.fpEnd` in the [refinement proofs](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Lifetime/Refinement.lean)
track requests and buffers by destination and stride. No stage can release
its buffers while its requests remain live. A pending exchange keeps its
own reader until its wait, even when a progress poll has already retired
the requests and widened the received 32-bit words.

A logical close enters the Window stream before the closing operations.
The lifetime stream observes its return afterwards. The checker compares
the order of closes separately from the order of their MPI operations.
Without `--lifetime` the original two-stream command still works.

## Check a coordinated preparation failure

A local veto must keep **every rank** out of user code. In the
[shared example](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/shared.llo), rank 0 needs 80 arena bytes and
rank 1 needs 56. A 64-byte limit produces an asymmetric rejection.

```sh
llvos examples/shared.llo -o build/shared
rejected=$(mktemp -d)
if LLVOS_LIFETIME_TRACE="$rejected" LLVOS_ARENA_LIMIT_BYTES=64 \
   mpirun -np 2 ./build/shared
then
  echo "unexpected success" >&2
  exit 1
fi
llvos --check-lifetime-trace examples/shared.llo 2 "$rejected" --rejected
```

```text
verified coordinated rejection on 2 ranks, 16 events, 3 resources, 0 requests, 2 finalizations
```

Both ranks release the shared communicator. Only rank 1 acquired an ORC
engine in this run. It releases that engine after MPI returns. A rejected
rank can also own a partially prepared engine. The verifier checks the
engine that was actually acquired. It requires at least one local veto,
a global no vote on every rank and an empty user body. A rejection can
happen before layout binding succeeds. This check establishes cleanup
and vote consistency. The diagnostic from the launcher explains the
reason for the veto. Each checker mode rejects the opposite outcome.

With [host admission](llo.md#launch-policy) enabled, an ordinary allocation
also needs a shared-domain communicator. Each `arena-free` is followed by
`host-release` after a domain barrier. The lifetime checker requires the
domain to stay live through the barrier. A faster rank cannot allocate
against bytes a slower member has yet to return. The PMPI suite checks
the actual communicator and the position of this call for both arena kinds.

## From physical events to Lean evidence

1. The [launcher](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Launch.cpp) saves the calling thread before
   `MPI_Init_thread`. Once initialization succeeds, it checks MPI 5.0 and
   a thread level of at least `MPI_THREAD_FUNNELED`. Ranks compare the
   adapter, image and capture flags before a conditional communicator
   split. The header needs the common run ID and observed domain map, so
   the recorder writes startup observations after discovery.
2. [Replay](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Lifetime/Replay.lean) derives the stable order from
   `Protocol.bind`, `plan.project` and `Storage.commands`. It includes idle
   ranks, zero-byte exposures, per-PID jobs, every request slot, field
   counts, task coverage, explicit drops and the final sweep. It uses
   the actual local thread level, JIT availability and readiness vote.
   [Certification](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Lifetime/VerifyTrace.lean) validates all ranks
   and ties those inputs to the observed records.
3. [Observation](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Lifetime/Observation.lean) checks variable
   completion times separately. A successful `MPI_Testall` can retire
   an outstanding vector while a CPU future is being waited on.
   `MPI_Waitall` can retire it at the matching ticket wait. Each completed
   vector must contain only `MPI_REQUEST_NULL` slots. The reader remains
   live until its explicit return, even after MPI completion.
4. The [ledger](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Lifetime/Ledger.lean) prevents duplicate live keys,
   use without acquisition and release with live dependents. Each request
   depends on its reader, which depends on the source field and group.
   A stencil task depends on its output arena and all its input read
   tickets. Each `stencil-read` retains its input arena through `task-done`,
   even if several reads use the same arena. The matching `stencil-return`
   events release the reads in reverse order at the same source wait.
   The synchronous halo exchange finishes before `task` and leaves no
   pending requests. Its per-boundary messages appear in `LLVOS_TRACE`.
   A shared lock depends on the mapping and thus on its allocation and
   communicator. A fence depends on an RMA window and its LLO loan.
   A nonfinal additive close leaves its physical loan live until the
   last close commits the group and completes any required acknowledgement.
5. [Field replay](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Lifetime/Fields.lean) uses the checker's
   `Access.step`. A field has one owning C++ reference. Each borrowing
   exchange holds another reference. The observed number of readers
   must match the model after every acquisition and return.
6. [World replay](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Lifetime/World.lean) projects groups, read
   loans, tasks and logical windows to starts and their matching returns
   to completions. A successful projection must equal the checked program's
   lifecycle. Coordinated rejection has just `init, drain, finalize, close`.

[Refinement theorems](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Lifetime/Refinement.lean) apply to the
actual event family stored in `Lifetime.Run`. `Safe.cut` gives a reachable
World and a sound physical inventory at every record boundary.
`Safe.pending` identifies the count in that World with the length of
the [distinct unresolved tickets](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Lifetime/Tickets.lean).
For example, just after step 16 in the example, only exchange 1 and
window 9 remain logically pending. Both windows 8 and 9 still retain
their physical loans until the group commits at step 19.
`Safe.balanced` proves conservation for each key. `Safe.drop` requires
exclusive ownership immediately before destruction. `CheckedTrace.agreement`
and `CheckedTrace.projection` connect the rank lifecycles to one program.

`Safe.atDrain` proves that the runtime enters drain from `active 0`
with no unresolved tickets. The permitted resources are fields, workers, a shared
communicator and a JIT. After the sweep and joins, `CheckedTrace.quiescent`
gives `World.draining 0` and exactly one remaining lease, the JIT, at
the call boundary. `Verified.finalization` covers rejection with or
without an engine. `Safe.once` counts one initialization, drain, finalization
call and successful return per rank. The checked suffix requires the
return on the owner thread, then JIT disposal if applicable. The final
physical inventory is empty.

## Files and trust boundary

[RankTrace](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/RankTrace.cpp) creates `rank-R.llvlife` exclusively
with requested mode `0600`. The first line is
`LLVOS_LIFETIME_TRACE 1 N R RUN_ID`. The next two lines contain the domain
array and checked image. Each subsequent event has a name, zero-based
instruction index, resource ID and any numeric arguments. Launch records
use zero for both index and ID. For example, rank 0 may report

```text
read-loan 3 2 0 2
request 3 2 0 0 1
```

Ticket 2 took the second reader of field 0 and posted a receive in slot
0 from rank 1. A later `retired 14 2 4 1 4` reports four slots completed
by a blocking wait, all null. `read-return 14 2 0 1` leaves one reader.
An early completion would use the CPU wait's index and blocking flag 0.
The [event labels](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Trace.lean) and [decoder](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Lifetime/Observation.lean)
give the argument order for other events.

The final `end` marker requires a successful MPI return and successful
teardown of any JIT. Only the lifetime stream can close on a coordinated
rejection. Failed initialization produces no rank trace. Failure before
image or mode agreement has no common capture. Fatal MPI errors take the
abort path. Missing files, incomplete streams, failed finalization and
inconsistent rank families cannot establish normal closure.

The [PMPI test](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/lifetime_profile.py) links an
[independent interposer](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/lifetime_probe.c) only into test binaries.
It tracks actual request slot addresses, window handles, epochs, shared
communicators, votes, coverage, acknowledgements and owner-thread shutdown.
For fixtures with deterministic completion order, the test compares the
intercepted resource calls with LLVOS recording enabled and disabled. It
also checks early image rejection. Single-process fault injection covers
failed initialization, an insufficient thread level, an MPI error leading
to abort, an error return after real PMPI finalization and a false
main-thread observation.

```sh
ctest --test-dir build/native -R lifetime_profile -V
```

The evidence is conditional on faithful recording. The files are
unauthenticated. The model covers the CPU adapter's tracked resources,
excluding private MPI allocations, allocator metadata and LLVM internals.
There is no global wall-clock order, proof of progress or proof that all
possible native executions emit faithful records. The [multi-host check](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/multihost.md)
adds an observed placement and groups resource balances by kernel. Its
two Linux guests share one physical Mac. CUDA and physical cluster
qualification remain separate work.
