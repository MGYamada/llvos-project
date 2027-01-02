# LLVM and linear control validation

> Historical design and [source snapshot](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096).
> For the current compiler, see [LLO 1 on LLVM and MPI](llo1-llvm.md).

The 2026-12-27 implementation was developed from `origin/main` at
`a615f4391b474c144df16484409a091259e2ac61`. Two clean local checkouts
used the same verification snapshot, `299a3345b50278be45e859bbd762c81ba6d25908`.
Its Git tree is `11489b4cfb6b633696fab63f2cd644301ed7f375`.
The snapshot commit is local to the verification checkouts. The
[implementation commit](https://github.com/MGYamada/llvos-project/commit/f6177d3004448d7f69d6f7d52003ada111d43de1)
has the identical Git tree. This report was added in a separate commit.

## Environment

| Component | Tested configuration |
| --- | --- |
| Host | Apple Silicon, macOS, arm64 |
| Toolchain | Lean 4.36.0, LLVM and Clang 23.1.7, shared LLVM, Release build |
| Communication | MPICH 5.0.3, MPI standard 5.0, single host, `FI_PROVIDER=tcp` |
| Build | CMake 3.31.6, Python 3.9.6 for CTest, Python 3.15.2 for the CI driver, image and adapter ABI 8 |

The public [CI driver](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/scripts/ci.sh) ran independently in each
checkout. Both checkouts started with empty project build directories
and used the installed toolchain. The proof job used the local package
cache for the pinned Mathlib dependencies. File contents and executable
flags matched across all 242 input files.

## Results

| Check | Result |
| --- | --- |
| `bash scripts/ci.sh native` | Passed, all 19 required CTest suites ran, including the 16 pre-existing suites |
| Before CMake | `lake build`, `lake test`, structured diagnostics, 20,000 and 40,000 instruction scaling cases passed |
| MPI version guard | Rejected MPI standard 3.1 before the positive MPI 5.0 build |
| Qualification and concept | Inventory and evidence checks passed. The concept demo passed with 1, 2 and 3 ranks. |
| `bash scripts/ci.sh proofs` | Passed, including the audit checker self-tests and 339 axiom reports |
| Prior multi-host captures | 62 archived jobs replayed, 10 inconsistent variants rejected |

### Reader and execution

* [LLVM input](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/llvm_input.py) compared acceptance for both
  suffixes with `llvm-as`. Cases included a library, a normal `@boot`,
  quoted names, metadata, globals and aliases, exceptions, multiline
  instructions, generated rank IR, invalid return types and broken
  dominance. Non-UTF-8 comments and CRLF line endings round-tripped.
  The standalone host example matched `llc` and the system compiler on
  exit status, stdout and stderr, with and without extra arguments.
  Missing entry points, unresolved symbols and an unsupported target
  failed at the expected stage.
* [Worker import](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/llvm_worker.py) checked direct helper calls,
  nested branches, multiple returns, loops, narrow integers and the
  existing floating and comparison syntax. The generated corpus covers
  120 functions at 15 integer widths. Standalone LLVM, LLVOS host
  execution, Lean, 1 and 3 MPI ranks and combined replay agreed.
  The triangular function also ran through both `spawn` and `launch`
  on 1, 3 and 5 ranks, with a bulk sum of 20.
* A separate read and re-emit check used Clang 23.1.7 with debug data
  at `-O0`, `-O2` and `-Os` for [C](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/control_probe.c) and
  [C++](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Control.cpp). All six modules matched byte for byte
  under both suffixes. The three command sequences in the
  [control guide](control.md) ran successfully. With the default CMake
  configuration and both tool overrides unset, the host returned 10
  and the worker and decision programs replayed on 3 and 4 ranks.

### Control, placement and memory

The [control suite](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/control.py) made 56 MPI launches, including
deliberate pre-execution vetoes. Successful launches compared per-PID
output with Lean and verified protocol, Window and lifetime streams.

| Scenario | Observed result |
| --- | --- |
| Linear joins | One task wrote the eight words on each run, giving the selected sum of 16 or 40. A single joined wait and separate waits were both valid. |
| Loop obligations | With 0, 1 and 3 continuations, each rank recorded 1, 2 and 4 task issues and waits. A live ticket crossed a 512-callback split. |
| Data flow | Stencil-pair transfers, pending exchange readers and returned additive loans survived valid joins. Duplicate moves, changed loans and omitted returns were rejected. |
| Grid | Four steps gave 96 for open boundaries and 256 for periodic boundaries on 1, 3 and 6 ranks. Every PID and every intermediate field matched the independent calculation. The 6-rank placement was `[5,1,5,0,5,1,0,1,1]`. |
| Feedback | The replicated sum controlled zero, one or several iterations and an early exit on 1 through 5 ranks. Final sums were 212 or 20. |
| World decision | With 5 PIDs on ranks `[3,0,2,3,0]`, rank 3 decided and rank 1 received without owning any PID. Omitting that rank was rejected. |
| Subgroup | PMPI held rank 0's receive until ranks 1 and 2 finished user work. Only 3 and 0 synchronized. A second example covered overlapping groups `[3,0,2]` and `[0,1,2]`. |
| Storage | Exclusive 64-byte alternatives fit. Independent 64-byte allocations required 128 bytes. A 64-byte private buffer and a peer's 32-byte shard required 96 bytes until the distributed release barrier separated the phases. |
| Replay | Swapped generations, incorrect edges, missing or duplicated receipts, early synchronization, reordered private operations and missing frees were rejected. |
| Backward replay | The [ABI 7 capture](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/fixtures/abi7) replayed with sums 8, 14 and 72. Startup with an old image and startup with mixed images were vetoed. The [older capture](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/fixtures/v0.1.0) still replayed. |

## Lean audit

The [audit list](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/proofs/Audit.lean) adds 31 reports for this work.
The [checker](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/proofs/check_axioms.py) accepted only `Classical.choice`,
`Quot.sound` and `propext` across all 339 reports. The following names are
relative to `LLVOS`.

| Module or namespace | Audited declarations |
| --- | --- |
| [SSA](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/SSA/Sound.lean) | `validated`, `successor`, `predecessor`, `phi_input` |
| [Control](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Check.lean) | `coverage` |
| [Control.Edge](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Linear.lean) | `rekey_ticket`, `conservation`, `join` |
| [Control.Checked](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Linear.lean) | `transfer`, `same_header`, `exit` |
| [Control.Names](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Names.lean) | `transport`, `Prefix.step`, `Prefix.safe`, `Prefix.unique` |
| [Control.Local](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Local.lean) | `alloc_fresh`, `access` |
| [Control](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Linear.lean) | `linear_prefix`, `Reference.Run.linear`, `Reference.Run.returned` |
| [Control.Protocol](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Protocol.lean) | `consume_iff`, `sequential`, `Route.account`, `projected` |
| [Control.Rights](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Rights.lean) | `conservation`, `complete`, `resume_iff`, `exactly_once`, `reorder` |
| [Control.Replay.Matched](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Control/Replay.lean) | `agreement`, `private_agreement` |

## Scope and reproduction

Use [one fresh checkout per job](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/ci.md) and run `bash scripts/ci.sh native`
and `bash scripts/ci.sh proofs`. The audit covers the checked Lean
representations and theorems listed above. The comparison corpus gives
finite evidence of LLVM compatibility. LLVM code generation, the FFI,
MPI progress and termination of arbitrary loops remain outside the proof.
Distributed worker import is restricted to the [replayable integer
subset](control.md#llvm-workers).

The historical multi-host run was checked offline. A new two-guest
`bash scripts/ci.sh vm` campaign was omitted. The machine had about 9 GiB
of free storage against the [guide's estimate](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/multihost.md#build-and-replay)
of 20 GiB. The current control examples ran on a single physical host.
