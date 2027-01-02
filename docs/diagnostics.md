# Source checker diagnostics

Use `llvos --check FILE.llo --json` to check a program without running
MPI or executing the entry. Use `-` for a buffer on stdin. The
[C, C++ and language server clients](sdk.md) read the same report.

## Version 1

The command writes one JSON object to stdout. Check `status` and the
process exit code before reading `diagnostics`.

| Status | Exit | Meaning |
| --- | --- | --- |
| `accepted` | 0 | Structural checks passed. The diagnostics array is empty. |
| `rejected` | 1 | The supplied program or bindings failed validation. |
| `error` | 1 | The command line, input file or toolchain prevented checking. |

A structural check lists entry parameters in declaration order under
`unbound`. For example, `llvos --check examples/llo1-reverse.llo --json`
produces the following report.

```json
{
  "version": 1,
  "status": "accepted",
  "diagnostics": [],
  "unbound": [{"name": "data", "type": "i64", "access": "mut"}]
}
```

Pass one `--llvos-arg=NAME=VALUE` per parameter to check a complete set
of bindings. A successful check then omits `unbound`. For example, use
`llvos --check examples/llo1-reverse.llo '--llvos-arg=data=[1,2,3,4]' --json`.
Choose one of multiple entries with `--entry=NAME` and supply calculation
libraries with [`--link-llvm`](llo1-llvm.md#direct-launch-and-llvm-helpers).

## Reading a rejection

Insert a second wait after the first in the [step example](../examples/llo1-step.llo).

```sh
awk '{print} /wait %t/ {print}' examples/llo1-step.llo | llvos --check - --json
```

```json
{
  "version": 1,
  "status": "rejected",
  "diagnostics": [{
    "code": "already-waited",
    "line": 12,
    "names": ["%t"],
    "message": "ticket already waited, moved or not available on this path. Wait exactly once on the live ticket on each path",
    "suggestion": "Wait exactly once on the live ticket on each path"
  }]
}
```

The checker reports the first error. The line is one-based or `null`
when the error has no source location. The `names` array lists relevant
local identifiers including their `%` prefix. When present, `suggestion`
also appears in the human-readable `message`. Match the [code](../LLVOS/Diagnostic.lean)
in client software. The message can change.

| Codes | What to check |
| --- | --- |
| `syntax`, `invalid-identifier`, `invalid-number`, `duplicate-name` | Check the `llo 1` header, tokens, constants, definitions and block labels. |
| `unknown-worker`, `unknown-instruction`, `malformed-instruction` | Check kernel or helper names, linked libraries and supported operations. |
| `invalid-argument`, `invalid-reference`, `type-mismatch`, `invalid-range` | Check arguments, dominance, types, lengths and numeric bounds. |
| `consumed-name`, `loan-conflict`, `resource-state` | Inspect the ownership and borrowing state on each incoming edge. |
| `unknown-ticket`, `already-waited`, `unjoined-operation`, `unreleased-allocation` | Wait once per launch and release each owned allocation before returning. |
| `input-error`, `usage-error` | Check input kind, file access, tool paths and command syntax. |

Some bounds and arithmetic checks depend on runtime data. A kernel failure
becomes visible at its corresponding [wait](llo1-llvm.md#ownership-and-execution).
The [diagnostics tests](../tests/diagnostics.py) exercise the source format,
line numbers, argument validation and rejection of retired syntax.
