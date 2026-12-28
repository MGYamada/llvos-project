# Using LLVOS commands with LLVM

After the [native build](../README.md#build-the-native-compiler-and-runtime),
prepend `$PWD/build/native/bin` to `PATH`. This adds `llvos`, `llvos-as`,
`llvos-dis`, `llvos-opt` and `llvos-lli` without changing which LLVM
commands your shell finds. CMake records the LLVM 23.1.7 tool directory
on the first line of `build/native/llvos.llvm`. The LLVOS tools use that
directory when invoking LLVM, even with compatibility aliases enabled.

```sh
(
  export PATH="$PWD/build/native/bin:$PATH"
  work=$(mktemp -d)
  llvm_bin=$(head -n 1 build/native/llvos.llvm)
  llvos-as examples/llvm-worker.llo -o "$work/worker.bc"
  "$llvm_bin/llvm-dis" "$work/worker.bc" -o "$work/worker.ll"
  "$llvm_bin/llvm-as" "$work/worker.ll" -o "$work/round.bc"
  "$llvm_bin/opt" -O2 "$work/round.bc" -o "$work/stock.bc"
  llvos-opt -O2 "$work/stock.bc" -o "$work/o2.bc"
  "$llvm_bin/opt" -passes=verify -disable-output "$work/o2.bc"
  llvos --check "$work/o2.bc" --json
  llvos --run-ref "$work/o2.bc" 5
  mpiexec -n 5 llvos-lli --llvos-broadcast "$work/o2.bc"
  llvos "$work/o2.bc" -o "$work/worker"
  mpiexec -n 3 "$work/worker"
)
```

The [example](../examples/llvm-worker.llo) includes an ordinary LLVM
`@main` that would exit with 10. The distributed entry calls the same
triangular-number worker on each PID and across a five-element region.
The sum is 20 for any of the tested world sizes. Use `llvos --run-ref`
at the same size and placement to compare per-PID output. Arrival order
across ranks is unconstrained.

## LLVM compatibility aliases

For scripts that already invoke `llvm-as`, `llvm-dis`, `opt` or `lli`,
add `build/native/compat/bin` first on `PATH` for just that script.
The aliases point to the same LLVOS driver and support distributed input.
The subshell below restores your normal commands on exit.

```sh
(
  export PATH="$PWD/build/native/compat/bin:$PWD/build/native/bin:$PATH"
  work=$(mktemp -d)
  llvm-as examples/llvm-worker.llo -o "$work/worker.bc"
  opt -O2 "$work/worker.bc" -o "$work/o2.bc"
  llvm-dis "$work/o2.bc" -o "$work/o2.ll"
  mpiexec -n 3 lli --llvos-broadcast "$work/o2.bc"
)
```

Use `command -v llvm-as` to check which directory supplies the command.
The aliases forward `--help` and `--version` to LLVM for script compatibility.
The four `llvos-*` commands report their own usage and the LLVOS and LLVM
versions. Reconfiguring an older build removes the old links to
`llvos-driver` from `build/native/bin`.

## Command behavior

| Command | Ordinary LLVM | One distributed program |
| --- | --- | --- |
| `llvos-as` | Stock assembler | Checks the entire mixed module, imports reachable workers and writes a standard LLVM module containing the checked program. The implicit output for `name.llo` or `name.ll` is `name.bc`. |
| `llvos-dis` | Stock disassembler | Produces reassemblable LLVM text containing the stored program. |
| `llvos-opt` | Stock optimizer and its normal passes | Accepts source, bitcode and disassembled IR. `-O2` or `-passes='default<O2>'` records the JIT policy. `-S`, `-passes=verify`, `-disable-output` and `-o` are supported. |
| `llvos-lli` | Executes stock `lli` before any MPI initialization. Arguments after the input and program stdin are preserved. | Executes `@boot` with MPI and ORC LLJIT. Accepts source, bitcode and disassembled IR. Supports `--jit-kind=orc` and the file modes below. |
| `llvos` | Verifies ordinary IR and links a host executable when it has a suitable entry point. | Inspects, interprets, replays or links the checked program. `llvos FILE.bc -o worker` embeds the image and policy. |

The interface covers LLVM **23.1.7**, one distributed input and the
[existing worker subset](control.md#llvm-workers). Use ordinary LLVM
commands for response files, arbitrary pass pipelines and other tool
modes. A distributed entry takes no program arguments. Multiple
distributed images in one module are rejected. The tools leave `clang`,
`llc`, system binaries and the LLVM library ABI unchanged. The native
build targets macOS ARM64 with shared LLVM and Linux ARM64 with static
LLVM. An executable belongs to the host platform on which it was linked.

Ordinary inputs retain the stock tools' diagnostics, output naming
and exit codes. The small command driver has no LLVM,
Lean or MPI dependency. It scans regular files using bounded storage.
Ambiguous inputs and pipes go through the linked reader before dispatch.
Use `-` for streams, including a binary pipeline. Named pipes and
interactive terminals follow the stock tool path in automatic mode.

```sh
llvos-as examples/llvm-worker.llo -o - | llvos-opt -O2 -o - | mpiexec -n 3 llvos-lli --llvos-broadcast -
```

MPICH 5.0.3 on Linux has been observed to drop piped or redirected input
above about 64 KiB before LLVOS starts. For larger programs, write the
bitcode to a file on rank zero's host and use
`mpiexec -n 3 llvos-lli --llvos-broadcast job.bc`.

## Choosing optimizer passes

For `llvos-opt`, a file, `-`, `/dev/stdin`, `/dev/fd/0` and an omitted input name use
the same checks on distributed source, bitcode and disassembled IR.
In a pipeline you can write either `llvos-opt -O2 - -o -` or
`llvos-opt -O2 -o -`. The compatibility alias `opt` uses the same rules.

| Option | Effect on a distributed program |
| --- | --- |
| `-O2` or `-passes='default<O2>'` | Request O2 on each rank's compute functions at JIT time. |
| `-passes=verify` | Check the stored program and the LLVM module while keeping the existing JIT policy. |
| Other levels or pipelines, such as `-O3` or `-passes=instcombine` | Report the unsupported request and exit 1 before writing output. |

The `-p` spelling and a separate pipeline argument also work, for example
`-p verify`. `llvos-opt --print-passes` prints LLVM's ordinary pass list
on stdout and describes the distributed choices on stderr. The alias
`opt --print-passes` preserves LLVM's output on both streams.

LLVOS asks the configured `opt` to distinguish separate option values
from input filenames and, for stdin, to check unfamiliar options
before reading the stream. An invalid value such as `--time-passes=bad`
gets LLVM's diagnostic even while the writer keeps the pipe open. This
extra check skips commands that load plugins, which can define options
of their own. Use stock `opt` for pipelines that require plugins.

## Running on multiple ranks

Use matching tool builds and compatible MPI 5.0 and system libraries on
every host. Shared builds also require the LLVM shared library. Choose one
mode for the whole job. Prefer `--llvos-per-rank` for local copies and
`--llvos-broadcast` for a single copy. The rank-zero host can differ from
the submit host.

| Invocation | Who reads the input | When MPI starts |
| --- | --- | --- |
| `llvos-lli FILE` | Every rank must see the same readable file. | After classifying the input as distributed. |
| `llvos-lli --llvos-per-rank FILE` | Every rank opens its own copy of the file. | Before opening the file, allowing coordinated refusal if a copy is missing. |
| `llvos-lli --llvos-broadcast FILE` | Rank zero reads and checks the program once. Receivers never open or stat the path. Use `-` for rank-zero stdin. | Before opening the file or reading stdin. |

For automatic mode keep `llvos-lli`, `llvos-tool` and `llvos-run` together.
For the explicit distributed modes only the dereferenced `llvos-lli` driver
and sibling `llvos-run` are needed. A rank reading mixed source also
needs the matching `llvm-as` and `llvm-dis`. Set `LLVM_CONFIG` on that
host if the configured paths are unavailable. Loading a distributed
`.bc` requires no external LLVM executable. A linked launcher needs
neither input, front end nor Lean installation at runtime.

In automatic mode each process classifies the input independently. A
missing file goes to ordinary `lli`, which reports the failed lookup.
Peers that recognized a distributed program wait up to five seconds for
MPI initialization and the first vote. A timeout prints a diagnostic and
terminates the waiting process with a nonzero status. The MPI launcher
determines the job status and may print its own cleanup messages on
stdout. For slow startup set
`LLVOS_MPI_START_TIMEOUT_SECONDS` to a positive integer on every rank,
for example `LLVOS_MPI_START_TIMEOUT_SECONDS=30 mpiexec -n 3 llvos-lli job.bc`.
The timer starts after input classification and stops before validation,
JIT compilation and execution. Ordinary LLVM programs keep control of
their own MPI startup.

The explicit modes enter MPI before opening any files and do not use
the automatic startup timer. In a coordinated refusal, the job returns 2
without printing any program results. The common startup protocol checks
the mode, complete image, JIT policy and trace options before opening
shared communicators.
Broadcast uses 16 KiB chunks and an extra agreement before applying the
rank-local launch settings. Each receiver validates the image and derives
its shared-memory requirement. After specialization, all ranks vote on
readiness before the first entry call. See [diagnostics](diagnostics.md#distributed-tool-errors)
and the [two-host procedure](multihost.md#distributed-input-delivery).

## Bitcode format

The [LLVM reader](../native/Bitcode.cpp) uses a private constant byte
array named `@__llvos_program` in section `__DATA,__llvos`. The array
has no trailing zero. An appending `@llvm.used` retains the constant.
The fields are ASCII and the length counts the exact bytes after the
last header delimiter.

```text
LLVOS|1|P|0|<byte count>|<canonical ABI 9 JSON>
```

Version 1 stores a straight-line program (`P`) or control graph (`C`)
and the default (`0`) or O2 (`2`) JIT policy. The [Lean reader](../LLVOS/Toolchain.lean)
decodes, checks and compares the canonical encoding. ABI 8 images remain
readable and are upgraded for execution. A dynamic read stores its offset
register, count and source line in the graph. No placement, launch
limits, host map or runtime MPI world size is saved. Source-level logical
layouts are part of the program. The stored image preserves distributed
semantics, including imported worker bodies. It does not reconstruct
comments, original LLVM formatting, or provide a host `@main` for stock
`lli`. Use the original source when editing a worker.

Stock `llvm-dis`, `llvm-as` and `opt -O2` preserve the program and
existing policy. The LLVOS optimizer changes the policy independently
of the JSON. Keeping this information separate preserves the identity
used by trace replay. At launch, the selected JIT pipeline runs
on generated compute functions after the worker checks and rank
specialization. The O2 path uses LLVM's function simplification and
vectorization passes with the native target. It leaves the MPI entry
sequence intact and enables no extra floating-point reassociation.
LLVM verifies the IR before and after optimization.

## Inspecting a run

Set `LLVOS_TRACE=1` to see the selected policy on stderr.
`LLVOS_JIT_DUMP` takes an existing, writable directory on each node.
Use a private directory per job. Files can contain program logic.

```sh
dump=$(mktemp -d)
llvos-opt -O2 examples/llvm-worker.llo -o "$dump/optimized.bc"
LLVOS_TRACE=1 LLVOS_TIMING=1 LLVOS_JIT_DUMP="$dump" \
  mpiexec -n 3 llvos-lli --llvos-broadcast "$dump/optimized.bc"
ls "$dump"/rank-*.ll
```

Each rank writes `rank-N.before.ll` and `rank-N.after.ll` for the actual
native target. The [measurements](ci.md#toolchain-measurements) separate
the per-rank phases from elapsed process and launcher time.
