# Checking native exchange and reduction

> Historical design and [source snapshot](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096).
> For the current compiler, see [LLO 1 on LLVM and MPI](llo1-llvm.md).

Use this check to answer three questions about an MPI run. Which value
reached each logical PID? Did every rank join the same operations in the
right order? Did each PID contribute exactly once to the result on the
rank that owns PID zero?

## Capture and check

Follow the [native build instructions](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/README.md#build-the-native-compiler-and-runtime)
and rebuild the program with adapter ABI 12. Use a fresh private directory
visible to all ranks. Files contain the checked image and application values.
For offline integer replay, the checker accepts complete version 9, 8, 7, 6 and 5 images
and programs expressible in version 4 or, for Flat and ring layouts,
version 3. Every rank and trace kind in one run must agree on the image
revision, run ID and placement. Any floating worker signature or operation
requires at least version 6, including an identity worker with an empty body.
Floating regions and `reduce.add … on all` require at least version 7.
[Control events](control.md#inspection-and-replay) and imported SSA workers
require at least version 8. Replication records a `broadcast` on every
rank and one `published` value per local PID. For a reduction the root
is PID zero. For `window.sum … on all` the root is the borrowing PID,
and the result is recorded in the Window stream. Combined replay checks
the concrete read and every published copy. Dynamic read offsets,
replicated window sums, extended bulk arguments, square roots and
imported floating graphs require at least version 9. An ABI 10 binding
records the single `i64` declaration and value. ABI 11 records all typed
parameters in declaration order. Pass the same
[boot arguments](toolchain.md#binding-a-boot-parameter) to replay.

```sh
llvos examples/protocol.llo -o build/protocol
trace=$(mktemp -d)
LLVOS_PROTOCOL_TRACE="$trace" mpirun -np 2 ./build/protocol
llvos --check-protocol-trace examples/protocol.llo 2 "$trace"
```

The [example](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/protocol.llo) posts two exchanges on a
seven-PID ring. Both use World tag 0. Rank 0 copies PID 6 to PID 0 locally
on each exchange. The other six edges cross ranks. The report counts each
message at the completed receive and each collective once per rank.

```text
verified 2 ranks, 110 events, 2 local copies, 12 messages, 8 joins, 4 MPI_Reduce calls, 14 terms
```

Inspect rank 0's incoming queue from rank 1 and the two reductions with
the [Lean example](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/InspectProtocol.lean).

```sh
lake env lean --run examples/InspectProtocol.lean "$trace"
```

```text
posted tickets [2, 2, 2, 3, 3, 3]
consumed tickets [3, 3, 3, 2, 2, 2]
consumed values [101, 103, 105, 1, 3, 5]
site 4 partials [15, 6] results [21]
site 5 partials [415, 306] results [721]
```

Both tickets post receives in increasing source PID order. The program
waits for ticket 3 before ticket 2. Lean compares the posting queues in
issue order, checks the observed wait order separately and associates
each completed packet with the request at its original issue step.

For `field.add`, [`CheckedTrace.fieldAdd`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Protocol/VerifyTrace.lean)
checks that both observed inputs cover exactly the local logical PIDs.
The result must equal their pointwise unsigned sum modulo 2^64 and match
the reference field. Only `published` records occur at this step. The
lifetime stream records `field-add` with both input sites and then `field`
with the output site and count, including zero on idle ranks.

## Combine with Window recording

[Mixed LLO](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/mixed.llo) keeps one exchange pending across a
Window epoch. The other exchange supplies both the additive contributions
and a reduction. One further reduction is never printed.

```sh
llvos examples/mixed.llo -o build/mixed
both=$(mktemp -d)
LLVOS_PROTOCOL_TRACE="$both" LLVOS_WINDOW_TRACE="$both" mpirun -np 3 ./build/mixed
llvos --check-traces examples/mixed.llo 3 "$both"
```

The program prints 10 and 60. The checker reports

```text
verified both protocols on 3 ranks, 1 field use, 5 linked snapshots
```

Both [Window](window-traces.md) and process checks run in full. The
[joint check](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/CombinedTrace.lean) requires the same launch,
image and domain map. For each `window.add` that reads a spawn, exchange,
pointwise sum, shard sum or reduction field, the actual snapshots must match the published
`(rank, PID, value)` multiset restricted to the requested participants.
`Run.samePlan` identifies the two FinSystem placements.
`Run.exchange_add` connects the snapshots to the selected neighbors and
`Run.reduce_add` connects the single writer on PID zero to the logical
sum. Literal operands, builtins and `window.sum` values stay within
Window replay. The two standalone commands each read only their own
file suffix.

To include [lifetime replay](lifetime-traces.md#cross-check-communication-and-lifetimes),
set `LLVOS_LIFETIME_TRACE` to the same fresh directory when launching
and append `--lifetime` to `--check-traces`. This checks physical retirement
of MPI request vectors separately from logical consumption at `wait`.

## What the runtime records

The [launcher](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Launch.cpp) checks image and capture-mode
agreement before any conditional communicator split. The
[writer](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/RankTrace.cpp) creates `rank-R.llvproto` exclusively
with requested mode `0600`. The first line is
`LLVOS_PROTOCOL_TRACE 1 N R RUN_ID`. The next two lines hold the shared
domain array and the checked image. Only successful execution followed by
successful `MPI_Finalize` produces an `end` marker. Missing, extra,
incomplete and inconsistent rank families are rejected. These files have
no authentication or integrity protection.

Each event begins with its kind, zero-based numeric instruction position
and ticket, site or memory handle. The remaining fields are decimal
unsigned words. Direction codes 0 through 5 denote `next`, `prev`,
`north`, `south`, `west` and `east` in that order.
A header below consists of the input site, direction, source PID and
destination PID. A peer is a physical rank.

| Event | Remaining fields | Observation |
| --- | --- | --- |
| `exchange` | input, direction, rows | Entry into the exchange adapter, including empty fibers |
| `boundary` | input, direction, destination PID, zero | Missing incoming slot filled locally |
| `no-send` | input, direction, source PID | Missing outgoing slot, no send posted |
| `copy` | header, value | Local delivery to a distinct result slot |
| `irecv` | header, peer, tag, count | Successful receive post |
| `isend` | header, peer, tag, count, value | Successful send post with a snapshot taken before posting |
| `wait` | expected, discard | Entry into a group or exchange wait |
| `completed` | issue step, request count | All requests for a nonempty remote group completed |
| `received` | header, peer, tag, count, value, issue step | Actual status, `MPI_Get_count` and received word in request order |
| `join` | expected, discard, local, total | Membership counts passed to and returned by `MPI_Allreduce` |
| `published` | PID, value | Actual local field after a wait (including print-and-discard), pointwise operation, broadcast or shard sum (including empty shards) |
| `term` | input, PID, value, running sum | One local contribution to `reduce.add i64` |
| `reduce` | input, root, count, partial | Completed `MPI_Reduce` with the local unsigned partial |
| `root` | PID, value | Published reduction result on the owner of logical PID zero |
| `broadcast` | input, root rank, type, value | Result copied from the owner of PID zero or of the window borrower |
| `memory` | opcode | Position of a memory callback relative to joins and reductions |

The [adapter](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Runtime.cpp) reads receive buffers only after
completion. [Progress](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Mpi.cpp) retains the first successful
`MPI_Testall` or `MPI_Waitall` statuses. Another worker can still be
running when the requests retire. The records expose completion at the
ticket's wait, without imposing an order on background progress or clocks
across ranks. A local-only ticket has no MPI completion record. A rank
with no PIDs still participates in each recorded join and integer reduction
with zero. Enabling `LLVOS_PROTOCOL_TRACE` adds the membership all-reduce for
spawn joins. With recording off, those joins check local membership only.

### Floating-point records

To inspect a [mixed-precision dot product](llo.md#mixed-precision-dot-product),
capture the run and inspect one rank's additions.

```sh
llvos examples/floating.llo -o build/floating
trace=$(mktemp -d)
LLVOS_PROTOCOL_TRACE="$trace" mpirun -np 3 ./build/floating
llvos --check-protocol-trace examples/floating.llo 3 "$trace"
grep '^fp-add ' "$trace/rank-0.llvproto"
```

Floating exchanges append a type code to `exchange`, `irecv`, `isend`
and `received`. The code is 1 for `f32` (one `MPI_UINT32_T`) or 2 for
`f64` (one `MPI_UINT64_T`). Integer records keep their original form.
All values in trace records are unsigned decimal encodings of the raw
bits. A copy preserves NaN payloads. An arithmetic result uses a canonical
NaN. A 32-bit value must have zero high bits.

Every event below has the step and destination site of its `fpReduce`
instruction. The packet header is stride, left PID, right PID, peer,
tag (4), count (1), type and local request slot. Slots start at zero
in each stage. Receive slots precede send slots.

| Event | Remaining fields | Observation |
| --- | --- | --- |
| `fp-term` | input, PID, bits | One local leaf in increasing PID order |
| `fp-stage` | input, type, stride, receives, sends, local pairs | One row, including empty rows |
| `fp-irecv` | packet header | Post a receive at the left owner |
| `fp-isend` | packet header, bits | Send the right subtree's value |
| `fp-completed` | stride, request count | Successful `MPI_Waitall` on a nonempty stage |
| `fp-received` | packet header, bits | Completed receive with actual peer, tag and count |
| `fp-add` | stride, left PID, right PID, left bits, right bits, result bits | Rounded addition at the left owner |

An unpaired subtree carries its existing bits with no `fp-add` event.
Only the rank owning PID 0 emits `root`. A singleton emits its leaf and
root without a stage. Exchange tag 0 remains independent of all stages.

## Lean evidence

[`Protocol.Native.readRun`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Protocol/VerifyTrace.lean) returns
a `Run p n`. Its `CheckedTrace` binds the actual streams to the plan from
`Protocol.bind p n` and the values from `Reference.protocolInputs p n`.
The pure `certify` function performs three checks.

1. [Ordered replay](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Protocol/Replay.lean) compares every event
   with the rank projection. The [sequential interpreter](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Reference.lean)
   computes all logical fields independently of the MPI route tables.
   `Matches.unique` gives uniqueness for fixed inputs and placement.
2. [Channel alignment](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Protocol/Conformance.lean) extracts the
   posted sends and receives, completed packets and World obligations
   from the records. `Aligned.fifo` and `Aligned.agreement` transfer the
   [plan proofs](protocol.md#proof-scope). `Aligned.delivery` and
   `Aligned.statuses` relate payloads and headers to their peers. Sorting
   completions by issue step preserves order within each ticket.
3. [Field accounting](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Protocol/Fields.lean) checks observed
   copies, boundary values, receipts, publications, membership, local contributions and
   root results independently of event replay. [Delivery](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Protocol/Delivery.lean)
   proves exact active source and destination coverage and the equality of
   every join result to the sum of local counts.
   [Integer reduction](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Protocol/Reduction.lean) regroups the PID values
   by rank using `CoTangent.i64_regroup` over addition modulo `2^64`.
   [Floating reduction](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Protocol/FPReduction.lean) orders observed
   publications by logical PID and checks every addition in the fixed tree.
   `CheckedTrace.fpReduce` proves coverage and the unique result at PID 0.
   `FPReduction.packet` connects every remote right operand to a matching
   send, receive post and completion with the same precision and payload.
   `CheckedTrace.fpReduce_eq` compares accepted runs with the same ordered
   input bits and precision, including runs with different rank counts.

The source-level theorems `CheckedTrace.exchange`, `wait` and `reduce`
take an instruction lookup in the original checked program.
`CheckedTrace.exchange_reduce` additionally shows that reducing an integer
exchanged field uses a permutation of the active source values padded
with boundary zeros. Its sum is published once on the owner of PID zero.
All sources are active for rings and wrapped axes. The [grid tests](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/grid.py)
also check open axes, including the all-boundary case. This covers equal
values, wraparound, reversed waits, idle ranks and unprinted results.

## Independent runtime checks and limits

Run `ctest --test-dir build/native --output-on-failure`. The tests also
compare [ordered stdout streams](llo.md#syntax-and-identity), including
repeated prints and waits that print and discard. A trace alone cannot
establish the order in which the program printed its fields. The
[PMPI test](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/protocol_profile.py) links a
[test-only probe](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/protocol_probe.c) into a separate executable.
It compares World peers, tags, counts, receive request ordinals, status
and payloads, unsigned sum arguments, roots and results at 1, 2, 3 and
8 ranks. Its 31-PID floating fixture also checks 32- and 64-bit
transfers, stride order, partial values and completion during a CPU
wait at 2 and 3 ranks. A [two-rank test](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/progress.cpp) exercises both early
and blocking completion with the runtime's request handling code.
The [integration suite](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/native.py) also folds 257 PIDs onto
two and three ranks. It waits for a CPU task with three tickets pending
and issues a fourth exchange from the first result it consumes. Each run
checks 1,028 deliveries and 771 reduction terms.

Two controlled changes leave the program's one printed sum unchanged.
Swapping 0 and 2 in two sends also preserves every partial and both sums.
Adding one to the second reduction input on rank 1 changes only the
unprinted result. The checker fails with the respective observations

```text
llvos: rank 1 event 35 received step=7 ticket=2 value expected 0, got 2
llvos: rank 0 event 59 root step=11 site=5 value expected 721, got 722
```

The guarantees apply to accepted observations. Faithful logging, the
parser and serialization, LLVM, ORC, native code, MPI and progress remain
trusted. The [multi-host suite](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/multihost.md) repeats the PMPI controls
across Linux kernels and checks the host partition of PID contributions.
Timing, unrecorded events, universal C++ correctness and liveness remain
outside the proof. Use small trusted programs.
Recording adds I/O and can change timing, and the offline interpreter
materializes full logical fields and memory regions.
