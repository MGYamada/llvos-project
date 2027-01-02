# Checking native Window executions

> Historical design and [source snapshot](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096).
> For the current compiler, see [LLO 1 on LLVM and MPI](llo1-llvm.md).

LLVOS can check a completed CPU run against the [FinSystem Window
protocol](window-protocol.md). Each MPI rank records its own operations.
Lean checks their order, exact payloads and owner updates against the
original program and the observed placement.

## Run a check

Use the [native build](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/README.md) with the matching `llvos` compiler on
your path. Rebuild the executable for adapter ABI 12. For a parameterized
program, repeat the [boot arguments](toolchain.md#binding-a-boot-parameter)
when checking a capture. ABI 10 fixes a single extent. ABI 11 also
binds independent lengths and scalar controls.
The Window trace format remains at version 1. Replay accepts complete
integer captures from versions 9, 8, 7, 6 and 5, the version 4 subset, and the version 3
subset for Flat and ring jobs. Floating fields require at least version 6.
Floating regions and `reduce.add … on all` require at least version 7.
[Control graphs](control.md#inspection-and-replay) require at least version 8 and
reconstruct the Window schedule on the selected path. The
standalone Window checker also reads complete version 2 captures with the
original three-field program and no launch overrides. For versions 2–4
the checker reconstructs the earlier RMA-first policy for ordinary reads
and writes. Versions 5 through 10 use the [per-fragment size rule](llo.md#window-routes).
Replay rejects mixed image versions and incomplete event sequences,
including writes without owner observations.

```sh
llvos examples/epochs.llo -o a.out
trace=$(mktemp -d)
LLVOS_WINDOW_TRACE="$trace" mpirun -np 3 ./a.out
llvos --check-window-trace examples/epochs.llo 3 "$trace"
```

The program prints results 391 and 194. The last command reports

```text
verified 3 ranks, 262 events, 13 snapshots, 21 owner updates
```

The 13 snapshots identify individual `(instruction, PID)` pairs. Each
owner update records a single word of a committed additive handle, even
when its delta is zero. At instruction 13, rank 1 receives 28 and 14 and
contributes 28 locally for handle 2. Its word at offset 1 goes from 0 to
70. Handle 3 then adds 11 to that word. Handle 5 has no issues and adds
zero. At instruction 16 a new epoch subtracts one modulo `2^64`.

Use the [Lean example](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/InspectEpoch.lean) from the repository
root to inspect that word through step 13 and type-check the relationship
between the two observations.

```sh
lake env lean --run examples/InspectEpoch.lean "$trace"
```

It lists 11 keys, partials `[28, 28, 14, 11, 0, 0, 0]` and owner
increments `[70, 11, 0]`. The three zero partials represent the three
participating ranks of the unused handle.

For a mismatch the checker exits unsuccessfully and identifies the first
differing event in the first failing rank. Rank, instruction, event, word
and offset indices are zero-based. Events on different ranks can happen
concurrently. The check compares each rank in order and relates endpoints
by their communication channels. It imposes no total wall-clock order.

## Capture contract

* Give all ranks the same capture mode and a fresh writable directory. For
  multiple hosts use shared storage or collect every rank file into one
  directory before checking. Existing rank files are never overwritten.
* Treat captures as **private application data**. They contain the checked
  program image and complete Window payloads. The writer requests mode
  `0600`. Use trusted inputs and small validation jobs. Capture introduces
  I/O, and the offline checker holds the traces and full reference arrays
  in memory. Neither step is needed for an ordinary launch.
* The [writer](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/RankTrace.cpp) records `rank-R.llvtrace`. The
  header contains the format version, World size, rank and a run identifier
  broadcast by rank zero. Next come the shared-domain leader array and the
  exact checked image, each on its own line. The domain array is empty for
  programs without shared allocations. Each event line holds its kind,
  source instruction, handle or group and decimal arguments.
* [Launch](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Launch.cpp) checks image, ABI and capture mode before
  domain discovery. The writer only emits `end` after successful execution
  and `MPI_Finalize`. The checker requires all rank files, one run ID,
  matching domain maps and the same checked image. These checks catch
  accidental mixing and truncation. They do not authenticate files.
* `LLVOS_TRACE=1` remains an independent diagnostic for route selection,
  allocation sizes and MPI version.

## What is compared

| Path | Observed obligations |
| --- | --- |
| All ranks | Open, read, write, add and close markers, absolute instruction numbers, participants and commit boundaries. Idle ranks enter required collectives. |
| Local or shared | Active borrower's load or store and data, shared query rank, extent and unit, plus ordered sync, domain barrier and sync where required. |
| MPI RMA | Exposure base, byte count and unit, two World fences per chunk, borrower Get or Put with actual target and relative displacement, data after the closing fence and window free. |
| Owner-local shards | Each `shard-read` or `shard-write` identifies a nonempty intersection by region, field, PID, local word offset and count. The next `data` records all words read or stored. |
| Exclusive write | Each owner records the final contents of its borrowed slice at close, including untouched words and results that the program never reads. |
| Messages | Ordered peer, tag, count, owner, offset, span and every payload word at both endpoints. Receives use MPI status and `MPI_Get_count`. |
| CoTangent | Per-PID snapshot, one integer partial or an ordered vector of floating words per participating rank and fragment, owner address and before, delta and after values, plus local and total fragment counts at distributed acknowledgement. |
| [Slice kernels](slice-kernels.md) | Each argument's mode and extent, read fragments, per-lane outputs, wait and commit boundaries, and the final contents of every published owner fragment. |

The [runtime hooks](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Memory.cpp) record successful MPI operations.
For a Put, the origin records its payload after completion. A separate
`stored` record at close observes each owner's memory while the exclusive
loan is still live. A passive RMA or shared-memory owner has no matching
receive operation. The scope is Window operations, excluding unrelated
MPI traffic such as ring exchanges and task joins. Use the
[joint checker](protocol-traces.md#combine-with-window-recording) to
check process traffic and field values passed to additive loans as well.
The [lifetime check](lifetime-traces.md) also follows the allocation,
locks, physical window handles and each outstanding loan through teardown.
It distinguishes a logical return from the last close that releases an
entire group of additive loans.

## Lean evidence

[`Window.Native.readRun`](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/VerifyTrace.lean) returns a
`Run p n` with the decoded rank streams and a `CheckedTrace`. The pure
`certify` function takes a checked program, the domain map and a rank family.
Its result binds the placement from `Protocol.bind`, the schedule returned
by `Storage.commands` and the values produced by `Reference.windowInputs`
to the same program. Four checks populate `Verified`.

1. [Ordered replay](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/Replay.lean) expands the certified
   schedule and compares every event. The [sequential interpreter](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Reference.lean)
   supplies issue values and immutable memory states at reads, after
   shard fills, at write closes and at additive commits.
2. [Projection alignment](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/Conformance.lean) independently
   compares control signals and active endpoints with `Schedule.project`.
   `Aligned.fifo` equates the two ends of each channel, including payloads.
   `Aligned.receive` connects packet headers to the receiving projection.
   `Aligned.agreement` recovers the common expanded rounds.
   `Aligned.acknowledged` proves that recorded per-rank fragment counts
   sum to the total returned by the acknowledgement. `chunks_cover`
   and `chunks_bound` prove complete, ordered spans with positive counts of
   at most 65,536 words.
3. [Receipt reconstruction](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/Receipt.lean) joins each
   actual receive or local partial to snapshots at its source rank. The keys
   are reconstructed offline. Each integer partial carries one word.
   For floating regions the running integer sum is a transport checksum.
   Every raw leaf is also transferred and compared in order.
   `Delivered.keys` recovers the exact sequence from `Schedule.received`
   for each owner word through any instruction.
4. [Owner accounting](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Window/Evidence.lean) independently joins
   recorded updates to snapshots by handle, checks multiplicities and
   verifies each update. `Covers.exactly_once` counts each source key
   through a prefix. `Verified.owner_sum` equates the cumulative integer
   increments and received partials. `CheckedTrace.refines` connects the
   duplicate-free received keys to the source program. For floating
   regions, `Covers.floating_update` checks the [ordered tree](window-protocol.md)
   and the rounded owner addition. Ordinary writes may replace a word.

For a slice call, `slice-open` corresponds to a lifetime loan. Each
`slice-input` and `slice-output` header gives the primary source rank,
logical offset and chunk length. The following `data` record contains
the raw words. A `slice-wait` records whether that argument commits.
On commit, `slice-stored` identifies the destination region, packed
offset and chunk length, followed by the owner's actual data. Replay
uses the independent kernel evaluator and matches the argument returns
against the lifetime stream. These records are separate from scalar
window partials.

## Tests and trust boundary

`ctest --test-dir build/native -V` runs the [Lean tests](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/Tests.lean),
[real MPI runs and damaged captures](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/native.py), and a separate
[profiling test](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/window_profile.py). Only the profiling executable
links the [PMPI probe](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/mpi_probe.c). It compares independently
recorded calls and message data with the C++ hooks. One test exchanges two
in-flight partial values destined for rank zero. The final output and every
owner update stay unchanged. Replay rejects the first altered receive.
A second test changes Put data while preserving their sum. The owner
check detects the difference at close, before any subsequent read.
Another test subdivides a shared communicator so a single Put uses both a
mapping and messages on one host.

The theorems concern accepted decoded observations. They rely on faithful
instrumentation, the file reader and the execution of the checker. They
cannot establish correctness for unobserved executions, C++ pointer safety,
LLVM or ORC semantics, MPI progress, or physical visibility of unobserved
writes. A process failure before finalization leaves an incomplete run.
The [multi-host suite](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/multihost.md) exercises actual Get, Put and message
calls across Linux guests, including a mixed mapped/message Window.
Physical network fabrics and GPU execution remain untested.
