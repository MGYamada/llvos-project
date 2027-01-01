# Source checker diagnostics

A distributed program must begin with `llo 1` after comments and blank
lines. A missing or duplicate declaration or an unsupported generation
is a source syntax error. Standalone LLVM input needs no declaration.
The JSON schema version is independent of the [LLO ABI](llo-1.ja.md).

Run `llvos --check FILE.llo --json` to check one source file without MPI.
Use `llvos --check - --json` to check a buffer on stdin. The
[installed C/C++ and editor clients](sdk.md) use the same schema.
The command prints one JSON object on stdout, including on failure.
For example, run `llvos --check tests/invalid/partial-cotangent.llo --json`.

```json
{
  "version": 1,
  "status": "rejected",
  "diagnostics": [
    {
      "code": "uncommitted-epoch",
      "line": 11,
      "names": ["%second"],
      "first": "close %second",
      "suggestion": "Use 'close %second' first",
      "message": "range [0,2) still belongs to an uncommitted accumulation epoch. Use 'close %second' first"
    }
  ]
}
```

In [this program](../tests/invalid/partial-cotangent.llo), `%first` has
already closed. The read on line 11 needs the epoch to commit. Move
`close %second` before the read, keeping it after the last use of `%second`.

## Version 1

| Status | Exit | Meaning |
| --- | --- | --- |
| `accepted` | 0 | The requested checks passed. The diagnostic list is empty. Check `unbound` for outstanding inputs. |
| `rejected` | 1 | The checker found a problem in the program. |
| `error` | 1 | The checker could not run on the input. Check the invocation or file. |

For `llvos --check examples/profile.llo --json`, a successful structural
check also includes `"unbound":[{"name":"N","type":"i64"}]`. Append
`--llvos-arg=N=512` to check that binding. A successful concrete check
omits `unbound`. Neither check runs the program or reserves memory.
For multiple parameters, `unbound` lists the declarations in source
order. To check a concrete binding, supply every `--llvos-arg=NAME=VALUE`
once. Supplying a partial list is an error.

Use `status` and `code` for decisions. The English wording can change.
Each diagnostic has a one-based `line` or `null` if no location applies,
an array of relevant `%`-prefixed source `names` (possibly empty) and a `message`.
The message matches the plain text after the file and line prefix.
When present, `suggestion` gives just the repair advice from that message.

An optional `first` gives a specific statement that needs to happen before
the failing operation or before return. Check for an existing statement
that can move earlier. Inserting a duplicate wait or close can itself be
an error. Multiple open handles in an uncommitted epoch appear together
in `names`. Their close order is free, so there is no single `first`.

Checking stops at the first error, except at `ret void`. There the array
contains one entry per outstanding resource, located at its creation line.
Each entry lists that resource first in `names`. For a deferred contribution
or a borrowed field, the remaining names identify open handles or pending
exchanges. Several entries can share a prerequisite.
A partial allocation needs a merge before release. An allocation with
outstanding loans needs those loans returned before release. The list order
does not prescribe a repair order. A missing brace points to the opening
definition. An input with only ordinary LLVM may omit `@boot`.

Without `--json`, success prints `FILE.llo: OK` on stdout. Failure prints
only the first diagnostic on stderr. Lean callers can use
[`LLVOS.compileDetailed`](../LLVOS/Verify.lean) to get structured errors.
`LLVOS.compile` keeps its string error interface. Both handle the original
straight-line language. Use [`LLVOS.parseInput`](../LLVOS/Input.lean) or
`LLVOS.parseBytes` for the CLI's LLVM, mixed and control-graph dispatch.

## LLVM and control flow

* Plain LLVM uses the pinned assembler and verifier. A parse error keeps
  its input line and the LLVM message, with the column when available.
  Module-wide verifier errors can have a null line. Missing LLVM tools
  produce `error` with `input-error`. Missing `@main`, unavailable definitions
  and target code generation errors are diagnosed during host compilation.
* Mixed modules retain the original line numbers in the LLVM portion.
  For an unknown LLO worker operation, the checker keeps the LLO repair
  suggestion when LLVM rejects the same line or its tools are unavailable.
  LLVM operations such as `shl` still require the LLVM reader.
  A valid LLVM function that cannot be replayed as a worker is diagnosed
  at the first `spawn` or `launch` that requests it. Follow any named
  callee in the message to inspect a transitive operation.
  For a [Clang integer worker](control.md#clang-generated-integer-workers),
  a return range check reports the promised interval and either an
  insufficient upper bound or the absence of a supported bound. One
  unproved return is enough to reject the function, even inside a helper.
  For an `alloca` diagnostic, check that a single slot receives the
  original argument once, that every load follows that store, and that
  no other instruction uses the address.
* A root-only reduction produces a field on PID 0. Add `on all` to
  `reduce.add i64` for a replicated register. A branch needs an `i1`
  comparison. To display an integer register use `%t = spawn @identity(i64 %x) on 0`
  and `wait %t`. A failed private access points to the operation, and
  inconsistent private ownership points to the allocation on the affected arm.
* A scalar `phi` needs an input of the declared width available on every
  incoming edge. A linear `phi` must transfer a live name with matching
  loan conditions. For an invariant mismatch, inspect the named edge,
  the merge line and the first predecessor's state. A pending ticket can
  cross the edge once, even if several outgoing branches mention it.
* A rank named in a protocol needs a feasible path at source checking
  time. At launch, every feasible path for every actual rank must match
  the projection. The reference and inspection commands locate an
  inaccessible PID at the `extract` line and name its block and field.
  A choice outside the world points to its declaration. Numeric block
  and join IDs correspond to `--emit-protocol FILE SIZE RANK` for a
  valid placement. Executable images omit source locations. To locate
  a preparation error, run `llvos --run-ref FILE.llo SIZE` on the original
  source file with the same
  `LLVOS_PLACEMENT`. A rank with no logical PID may still need a
  receipt to enter a World operation. See [decision.llo](../examples/decision.llo).
* An instruction-limit diagnostic describes incomplete reference execution.
  The distributed path and its trace cannot be certified from that prefix.
  For a replay mismatch, compare the rank, event, dynamic site and decision
  generation against the [recording guide](control.md#inspection-and-replay).

## Distributed tool errors

For installation failures, run [`llvos doctor --json`](toolchain.md#choosing-a-diagnostic-profile)
on the affected host. Select `--profile runtime` for a bitcode-only node
or `--profile source` when that node reads mixed source. Check the
reported path and remedy. Unset stale `LLVOS_LINK_CONFIG` and `LLVM_CONFIG`
overrides before diagnosing a moved installation.

Start with `llvos --check FILE --json` on the failing input. For a mixed
source, `llvos-as` and `llvos-lli` use the same worker and ownership
checks. For example, [partial-cotangent.llo](../tests/invalid/partial-cotangent.llo)
reports line 10 and suggests `close %second`.

| Symptom | Recovery |
| --- | --- |
| Missing native bitcode reader | Run the [native build](../README.md#build-the-native-compiler-and-runtime). Keep `bin/llvos-tool` alongside the configured build's `llvos.link` directory. |
| Invalid LLVOS bitcode, unsupported version, missing `@llvm.used`, bad policy or noncanonical image | Reassemble the original source with `llvos-as`. Verify with `llvos --check`. Stock LLVM can validate the outer module without checking its program. |
| Multiple distributed programs | Supply one whole module containing the boot entry and its workers. |
| Unsupported optimizer option for a distributed program | Use `llvos-opt -O2` for rank-local JIT optimization or `llvos-opt -passes=verify -disable-output` to validate the input. The [pass list](toolchain.md#choosing-optimizer-passes) covers ordinary LLVM IR. |
| Missing file or failed lookup on only one host | Use `llvos-lli --llvos-broadcast FILE` if rank zero has the input. Use `llvos-lli --llvos-per-rank FILE` to check the local copy on every rank after MPI initialization. |
| MPI startup timed out in automatic mode | Check other ranks for a failed lookup or ordinary LLVM input. Use the same explicit input mode on every rank. For slow startup, increase `LLVOS_MPI_START_TIMEOUT_SECONDS` from its default of 5. |
| Expected distributed bitcode or a `define llo @boot` entry | For ordinary LLVM, drop the LLVOS-specific flag. Use `llvos-lli` for distributed input. If using an alias, check `command -v lli`. |
| Missing, duplicate or unknown `@boot` argument | Pass one `--llvos-arg=NAME=VALUE` per [declared parameter](control.md#boot-parameters), without `%`. Omit these flags for `@boot()`. |
| Parameter out of range or too small for a slice | Use an unsigned decimal from 1 through 2^60−1 that accommodates the indicated split or window. A later dynamic offset can still fail at runtime. |
| Inconsistent global program or launch options | Check that all ranks use matching binaries, input, JIT policy, trace modes and launch settings, including the same boot argument even with `--llvos-broadcast`. |
| Rank preparation failed | Inspect the rank and reason on stderr. Check placement, arena limits and write access to any JIT dump directory. No rank enters the program after a failed readiness vote. |
| Different JIT policy, world size, rank or program image in `--inspect` | Select the [dump](toolchain.md#inspecting-a-run) from this launch. Use the same input policy, binding and placement settings. An O2 dump requires the O2 input. |
| Unknown worker name or source line | Older or stripped modules can lack [call metadata](toolchain.md#bitcode-format). Inspect the original source to recover the names and lines. |

The [explicit file modes](toolchain.md#running-on-multiple-ranks) enter
MPI before looking up the input. An input refusal before image agreement
has no replayable rank capture. A readiness refusal after agreement can
be checked with the existing `--rejected` replay where applicable.

## Codes

| Code | Meaning |
| --- | --- |
| `syntax` | Invalid declaration, definition boundary or return. |
| `invalid-identifier` | Invalid identifier spelling or sigil. |
| `invalid-number` | A number is malformed or exceeds its limit. A floating bit literal has the wrong width, or a nonzero decimal rounds to zero or infinity. |
| `type-mismatch` | A scalar type, operand, worker signature or cast is incompatible with the instruction. Use an explicit [worker conversion](llo.md#floating-point-values) when changing precision. |
| `duplicate-name` | A declaration reuses a name or binds a reserved name. |
| `unknown-worker` | No worker has that name. |
| `unknown-instruction` | Unknown process or worker operation. |
| `malformed-instruction` | The operands or instruction form are incomplete or misplaced. |
| `invalid-argument` | An operand or result is unsupported by this instruction. |
| `invalid-target` | Invalid layout, PID, direction or exchange route. |
| `invalid-reference` | A value is missing or has the wrong kind. |
| `consumed-name` | An earlier instruction consumed this name. |
| `unknown-ticket` | The name does not identify a pending operation. |
| `already-waited` | A previous wait consumed this ticket. |
| `target-mismatch` | A field does not cover the required participants. |
| `window-right` | Missing or incompatible read, write or add access. |
| `window-mode` | Unsupported window participants, storage or route. |
| `invalid-range` | Invalid allocation, slice, split, merge or release extent. |
| `loan-conflict` | A task, exchange or window still holds a conflicting loan. |
| `uncommitted-epoch` | A closed additive handle still has contributions awaiting commit. |
| `resource-state` | Invalid resource use or lifecycle, including use of a released field. |
| `unjoined-operation` | A ticket still needs a wait at return. |
| `unclosed-window` | A window is still open at return. |
| `unreleased-allocation` | A region or slice remains live at return. |
| `input-error` | The source file could not be read. |
| `usage-error` | Invalid arguments to `--check` with `--json`. |
