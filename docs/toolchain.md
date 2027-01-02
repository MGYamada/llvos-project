# v0.1.4 toolchain archive

> Historical design and [source snapshot](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096).
> For the current compiler, see [LLO 1 on LLVM and MPI](llo1-llvm.md).

After the [native build](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/README.md#build-the-native-compiler-and-runtime),
prepend `$PWD/build/native/bin` to `PATH`. This adds `llvos`, `llvos-as`,
`llvos-dis`, `llvos-link`, `llvos-opt`, `llvos-lli` and `llvos-lsp` without changing which LLVM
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

The [example](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/llvm-worker.llo) includes an ordinary LLVM
`@main` that would exit with 10. The distributed entry calls the same
triangular-number worker on each PID and across a five-element region.
The sum is 20 for any of the tested world sizes. Use `llvos --run-ref`
at the same size and placement to compare per-PID output. Arrival order
across ranks is unconstrained.

## Installing and checking dependencies

The [native build](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/README.md#build-the-native-compiler-and-runtime)
supports a full installation or a runtime-only prefix. Run the following
from the checkout after building. Both installations can be moved.

```sh
(
  set -eu
  unset LLVOS_LINK_CONFIG LLVM_CONFIG
  work=$(mktemp -d)
  cmake --install build/native --prefix "$work/sdk"
  cmake --install build/native --prefix "$work/node" --component Runtime
  mv "$work/sdk" "$work/development"
  export PATH="$work/development/bin:$PATH"
  llvos doctor --json
  "$work/node/bin/llvos" doctor --profile runtime --json
  llvos-as "$work/development/share/llvos/examples/profile.llo" -o "$work/job.bc"
  mpiexec -n 3 "$work/node/bin/llvos-lli" --llvos-per-rank --llvos-arg=N=512 "$work/job.bc"
)
```

Use the full installation on the development host. The `Runtime` component
includes `llvos`, `llvos-lli` and the private commands they need.
`SDK` adds the assembler, disassembler, optimizer, linker, link configuration,
archives, examples and [C/C++ API, editor server and pass plugin](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/sdk.md).
`Compatibility` adds the optional LLVM command
names under `compat/bin`. The last two components extend `Runtime`.
`Runtime` installs the project [license](../LICENSE) and
[attribution](../NOTICE) under `share/licenses/llvos`.
Only `bin` belongs on the normal `PATH`. Preserve relative symlinks
when copying a prefix.

LLVOS finds its own files under `lib/llvos` relative to the resolved
driver. The `@llvos/` entries in `llvos.link` are relative to the location
of that file. External LLVM, MPI, Lean and system dependencies remain
at the locations selected when configuring CMake. For example, the
project-local MPICH build is an external dependency under `build/deps/mpi`.
To retire a checkout, configure against an MPI installation outside it.
The installed SDK does not include another copy of those toolchains.
Use compatible versions and library paths on the target host.

### Choosing a diagnostic profile

`llvos doctor [--profile NAME] [--json]` runs local checks without
initializing an MPI job. Version 1 JSON has `llvos`, `profile`, `status`
and `checks`. Each check gives its name, path, status, detail and a
suggested `fix` on failure. The command exits 0 when all checks pass
and 1 on error. Use `llvos doctor --help` to list the profiles.

| Profile | Checks |
| --- | --- |
| `sdk` (default) | Runtime and source checks, public LLVOS commands, configured LLVM tools, MPI launcher, host C compiler, Lean toolchain, link settings and archives. |
| `runtime` | Driver links, bitcode reader, runner, adapter ABI, loaded MPI and LLVM versions. External LLVM executables are unnecessary for distributed bitcode. |
| `source` | Runtime checks plus the assembler and disassembler selected for mixed source. `LLVM_CONFIG` can override that selection. |
| `application` | Probe the libraries used by this build's runtime. The probe uses the installed runner, including its embedded LLVM on static builds. The linked application itself needs no LLVOS installation. |

The checks report local dependencies. To verify a particular executable,
MPI transport or the thread support of a cluster, launch a job there.
Use the [deployment test](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/installation.py) for the relocation,
missing-file and independent-executable cases.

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
The five `llvos-*` compiler commands report their own usage and the LLVOS
and LLVM versions. Reconfiguring an older build removes the old links to
`llvos-driver` from `build/native/bin`.

## Command behavior

| Command | Ordinary LLVM | One distributed program |
| --- | --- | --- |
| `llvos-as` | Stock assembler | Checks the entire mixed module, imports reachable workers and writes a standard LLVM module containing the checked program. The implicit output for `name.llo` or `name.ll` is `name.bc`. |
| `llvos-dis` | Stock disassembler | Produces reassemblable LLVM text containing the stored program. |
| `llvos-link` | Use stock `llvm-link` for ordinary modules. | Links one `@boot` source with one or more LLVM worker modules. |
| `llvos-opt` | Stock optimizer and its normal passes | Accepts source, bitcode and disassembled IR. Records a [JIT policy](#choosing-optimizer-passes). `-S`, `-passes=verify`, `-disable-output` and `-o` are supported. |
| `llvos-lli` | Executes stock `lli` before any MPI initialization. Arguments after the input and program stdin are preserved. | Executes `@boot` with MPI and ORC LLJIT. Accepts source, bitcode and disassembled IR. Supports `--jit-kind=orc` and the file modes below. |
| `llvos` | Verifies ordinary IR and links a host executable when it has a suitable entry point. | `llvos --inspect FILE.bc` shows the checked program. The CLI also interprets, replays or links it. `llvos FILE.bc -o worker` embeds the image and policy. |

The interface covers LLVM **23.1.7**, one distributed input and the
[existing worker subset](control.md#llvm-workers). Use ordinary LLVM
commands for response files, arbitrary pass pipelines and other tool
modes. A distributed entry accepts zero or more
[typed scalar parameters](control.md#boot-parameters). Multiple
distributed images in one module are rejected. The tools leave `clang`,
`llc`, system binaries and the LLVM library ABI unchanged. The native
build targets macOS ARM64 with shared LLVM and Linux ARM64 with static
LLVM. An executable belongs to the host platform on which it was linked.

For ordinary inputs, `llvos-as`, `llvos-dis`, `llvos-opt` and `llvos-lli`
retain the stock tools' diagnostics, output naming and exit codes.
`llvos-link` requires a distributed entry. The small command driver has no LLVM,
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

## Linking separate workers

Use one source containing `define llo @boot` and one or more ordinary
LLVM 23.1.7 text or bitcode modules. The boot file may also contain
ordinary LLVM definitions and declarations. The arguments may be in
any order. Use `-` for one input stream. Output defaults to stdout.
The normal `llvm-link` command is unchanged.

```sh
(
  set -eu
  work=$(mktemp -d)
  llvm_bin=$(head -n 1 build/native/llvos.llvm)
  awk '/^define llo/{exit} {print}' examples/llvm-worker.llo > "$work/math.ll"
  awk '/^define llo/{body=1} body' examples/llvm-worker.llo > "$work/entry.llo"
  "$llvm_bin/llvm-as" "$work/math.ll" -o "$work/math.bc"
  llvos-link "$work/entry.llo" "$work/math.bc" -o "$work/job.bc"
  llvos --inspect "$work/job.bc"
  mpiexec -n 3 llvos-lli --llvos-broadcast "$work/job.bc"
)
```

The region sum is 20. The linker verifies individual modules, checks
explicit target triples, data layouts, public types, address spaces and
calling conventions, and links the definitions before importing the
reachable workers. It repeats admission on the combined program. The
distributed result is one unbound image. Supply the **source** for its
entry. Two entries, multiple distributed images, conflicting definitions,
undefined workers, cross-module calls to private functions, aliases and
indirect functions are rejected. The [tests](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/link_workers.py)
exercise Clang fixtures, transitive helpers, stdin, ORC, linking and replay.

Keep the linked bitcode with any traces. For example, after recording
the three trace families on three ranks, run
`llvos --check-traces job.bc 3 "$capture" --lifetime` with the original
`--llvos-arg` values. Replay compares the entire checked image.
Splitting the [profile example](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/profile.llo) at `define llo`
moves its dynamic Window from line 19 to line 9 in the new entry.
The graph stores that location for bounds diagnostics. A replay against
the old single-file source therefore reports `different program image`
even when all the numerical results agree.

### Starting with a C worker

With Clang 23.1.7 on `PATH`, compile the
[unsigned doubling function](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/fixtures/clang/twice.c) separately.
The [entry](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/fixtures/clang/boot.llo) calls it from both `spawn`
and `launch`. Run the following from the checkout.

```sh
(
  set -eu
  work=$(mktemp -d)
  src=tests/fixtures/clang
  clang -O2 -emit-llvm -c "$src/twice.c" -o "$work/twice.bc"
  llvos-link "$src/boot.llo" "$work/twice.bc" -o "$work/job.bc"
  llvos-opt -O3 "$work/job.bc" -o "$work/fast.bc"
  llvos --run-ref "$work/fast.bc" 3
  mpiexec -n 3 llvos-lli --llvos-broadcast "$work/fast.bc"
)
```

In both runs, `site=4` reports the sum 20. Sites 5 and 6 exercise
64-bit wraparound and return 0 and 18446744073709551614. Compare by
PID and site because the launcher can interleave output across ranks.
The Clang option controls the imported IR. The `llvos-opt` option
selects the later rank-local pipeline. See the
[admission rules](control.md#clang-generated-integer-workers) for
the supported subset of C output.

## Binding a boot parameter

For `define llo @boot(i64 %N)`, pass `--llvos-arg=N=VALUE` at execution
and replay. Use the name without `%`. Supply the option to every rank
even in broadcast mode. The broadcast sends the unbound program. Each
rank parses its own argument and compares the complete binding before
discovering shared memory or allocating user storage. Missing, unknown,
duplicate, invalid or inconsistent bindings cause a coordinated refusal.
Decimal spellings such as `00512` and `512` denote the same value.

For [multiple inputs](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/parameters.llo), repeat the flag in
any order. Names are case sensitive. Every declared input must be bound
exactly once. Omitting all flags during checking reports the unbound
signature. One `i64` retains its positive size range. With other
signatures, an `i64` used as an extent must be in 1 through 2^60 − 1 and
meet all slice bounds. Scalar-only integers accept unsigned decimal bit
patterns from 0 through 2^width − 1. `i1` also accepts `true` and `false`.
For `f32` and `f64`, use a [decimal or exact bit literal](control.md#boot-parameters).
Matching the argument vector across ranks and during replay includes the
exact floating bits.

```sh
mpiexec -n 3 llvos-lli --llvos-broadcast examples/parameters.llo \
  --llvos-arg=M=3 --llvos-arg=N=5 --llvos-arg=seed=7 --llvos-arg=enabled=true
```

This prints 35 and 3 on PID 0. The canonical binding uses declaration
order, including unused scalars. Replay checks the entire vector.

```sh
(
  set -eu
  work=$(mktemp -d)
  capture=$(mktemp -d)
  llvos-as examples/profile.llo -o "$work/profile.bc"
  llvos-opt -O2 "$work/profile.bc" -o "$work/fast.bc"
  llvos --check "$work/fast.bc" --json
  llvos --check "$work/fast.bc" --llvos-arg=N=512 --json
  llvos --emit-windows "$work/fast.bc" 3 0 --llvos-arg=N=512
  LLVOS_PROTOCOL_TRACE="$capture" LLVOS_WINDOW_TRACE="$capture" LLVOS_LIFETIME_TRACE="$capture" \
    mpiexec -n 3 llvos-lli --llvos-broadcast --llvos-arg=N=512 "$work/fast.bc"
  llvos --check-traces examples/profile.llo 3 "$capture" --lifetime --llvos-arg=N=512
)
```

Bind a [linked executable](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/README.md#run-one-program-at-several-sizes)
when launching it. Assembly, optimization and linking keep the parameter
unbound. `llvos-lli` also accepts a binding after a distributed input.
For ordinary LLVM, all arguments following the input go to the program,
including arguments spelled `--llvos-arg=...`.

## Choosing optimizer passes

For `llvos-opt`, a file, `-`, `/dev/stdin`, `/dev/fd/0` and an omitted input name use
the same checks on distributed source, bitcode and disassembled IR.
In a pipeline you can write either `llvos-opt -O2 - -o -` or
`llvos-opt -O2 -o -`. The compatibility alias `opt` uses the same rules.

| Option | Effect on a distributed program |
| --- | --- |
| No policy option | Preserve the existing policy. A fresh program uses a short pipeline on bulk loops. |
| `-O0` | Skip the LLVOS IR optimization pipeline. Verification and native code generation still run. |
| `-O1`, `-O2`, `-O3` | Select rank-local function simplification. O2 and O3 also request loop and SLP vectorization. |
| `-Os`, `-Oz` | Add `optsize`, and `minsize` for Oz. Use function simplification at O2 without the explicit vectorization passes. |
| `-passes='default<O2>'` | Same distributed policy as `-O2`. Substitute any level above. |
| `-passes=instcombine`, `-passes=simplifycfg`, `-passes=instcombine,simplifycfg` | Run the named passes on compute functions. |
| `-passes=verify` | Check the stored program and the LLVM module while keeping the existing JIT policy. |
| Other pipelines or multiple policy requests | Report an error before writing output. |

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

The selected pipeline is applied to generated kernels after specialization.
The MPI callback sequence stays under LLVOS control. Size policies are
defined here even when the configured stock command treats a flag differently.
Use [the pass plugin](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/sdk.md#llvm-pass-plugin) with stock `opt`.

## Reusing ORC objects

The on-disk object cache is **off by default**. Set `LLVOS_JIT_CACHE`
to an absolute directory owned by the current user, with mode 0700.
Create a new private directory on each host or let LLVOS create its
final component. The cache contains executable machine code. Only use
locations and accounts you trust.

```sh
(
  set -eu
  export LLVOS_JIT_CACHE="$(mktemp -d)" LLVOS_TIMING=1
  for run in 1 2; do
    mpiexec -n 3 llvos-lli --llvos-broadcast examples/llvm-worker.llo
  done
)
```

Look for `LLVOS cache` lines with `miss`, then `hit`. The key binds
the canonical launch, world size, rank, shared domains, specialized IR,
generator and adapter, policy, LLVM version, CPU features, triple and data
layout. Every run still checks the input, rank agreement, placement,
resources and generated IR. An explicit `LLVOS_JIT_DUMP` repeats the
IR pipeline on a hit so the requested observations are available.
Entries are checksummed, bounded at 128 MiB per object and published by
rename. Truncated, swapped and otherwise invalid entries trigger
recompilation. The checksum detects corruption and provides no
authentication. Manage the directory's total size externally. Remove
unused entries when the cache is idle.

## Running on multiple ranks

In v0.1.x the execution backend is CPU. An explicit `--llvos-backend=cpu`
selects that path. Requests for `nvptx` or `tile` fail collectively before
any device access. For `--emit-object`, `--emit-device-plan`, `--emit-ptx`,
`--emit-tile` and offline replay, see the [code generation guide](device-codegen.md).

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
and sibling `llvos-run` are needed. A copied pair uses the LLVM tool
directory recorded in the runner at build time. It can run from an
arbitrary directory without an adjacent SDK or `llvos.llvm` file.
Only ranks reading mixed source need the matching `llvm-as` and `llvm-dis`.
If the tools moved, unset any stale `LLVOS_LINK_CONFIG` and set
`LLVM_CONFIG` to the absolute path of the matching `llvm-config` on those
hosts. With `--llvos-broadcast` this applies only to rank zero.
Loading a distributed `.bc` requires no external LLVM executable.
A linked launcher needs neither input, front end nor Lean installation
at runtime.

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
readiness before the first entry call. See [diagnostics](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/diagnostics.md#distributed-tool-errors)
and the [two-host procedure](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/multihost.md#distributed-input-delivery).

## Bitcode format

The [LLVM reader](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/native/Bitcode.cpp) uses a private constant byte
array named `@__llvos_program` in section `__DATA,__llvos`. The array
has no trailing zero. An appending `@llvm.used` retains the constant.
The fields are ASCII and the length counts the exact bytes after the
last header delimiter.

```text
LLVOS|1|P|0|<byte count>|<canonical ABI 9 JSON>
LLVOS|1|T|2|<byte count>|<canonical ABI 10 JSON>
LLVOS|1|T|3|<byte count>|<canonical ABI 11 JSON>
```

Version 1 stores a straight-line program (`P`), control graph (`C`)
or unbound template (`T`) and a one-byte JIT policy. The original `0`
(default) and `2` (O2) retain their meanings. Other tags are `n` (O0),
`1`, `3`, `s`, `z`, `i` (instcombine), `c` (simplifycfg) and `p` (both).
Readers reject unknown codes. Fixed programs use ABI 9. A single `i64`
keeps the ABI 10 name, minimum extent, symbolic slices and control
graph. ABI 11 stores an ordered list of typed parameters, a minimum for
each, and a mapping from each dynamic allocation to its parameter.
Rebuild and relink all ranks with adapter ABI 12.
The [Lean reader](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Toolchain.lean)
decodes, checks and compares the canonical encoding. ABI 8 images remain
readable and are upgraded for execution. A dynamic read stores its offset
register, count and source line in the graph. No placement, launch
limits, host map or runtime MPI world size is saved. Source-level logical
layouts are part of the program. The stored image preserves distributed
semantics, including imported worker bodies. It does not reconstruct
comments, original LLVM formatting, or provide a host `@main` for stock
`lli`. Use the original source when editing a worker.

The optional named metadata `!llvos.calls.v1` holds a single node with
one LLVM metadata string. That string is a JSON array of pairs such as
`[["@triangular",31],["@triangular",34]]`, in source call order.
Only inspection reads it. The entries give display names and one-based
lines. Removing the table leaves the checked image, placement, generated
code and trace identity unchanged.

Stock `llvm-dis`, `llvm-as` and `opt -O2` preserve the program and
existing policy. The LLVOS optimizer changes the policy independently
of the JSON. Keeping this information separate preserves the identity
used by trace replay. At launch, the selected JIT pipeline runs
on generated compute functions after the worker checks and rank
specialization. The O2 path uses LLVM's function simplification and
vectorization passes with the native target. It leaves the MPI entry
sequence intact and enables no extra floating-point reassociation.
LLVM verifies the IR before and after optimization.

## Inspecting a distributed program

Use `llvos --inspect FILE [SIZE RANK [--jit-dump DIR]] [--llvos-arg=NAME=VALUE]... [--json]`
with mixed source, bitcode or disassembled IR. This works without MPI
startup. To see the underlying LLVM container, use `llvos-dis`.

```sh
llvos --inspect examples/llvm-worker.llo 3 0
llvos --inspect examples/profile.llo
llvos --inspect examples/profile.llo 3 0 --llvos-arg=N=512 --json
```

In [llvm-worker.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/llvm-worker.llo), worker 3 is
`@triangular`. Site 0 spawns it on line 31. Site 2 launches it across
the region on line 34. Look for `@worker3` and `@range3` in
`llvos --emit-llvm examples/llvm-worker.llo 3 0`. Site IDs identify
instructions in the checked program, so a loop revisits the same site.

Without a rank, inspection ignores launch settings. A template can
remain unbound. With a rank, supply the boot parameter if declared.
Inspection uses `LLVOS_PLACEMENT`, `LLVOS_HOST_LIMIT_BYTES` and
`LLVOS_WINDOW_DISABLE` as for offline IR emission. The predicted PIDs
describe which logical processes own work if the site executes. A rank
can contain a bulk kernel even when it owns no elements.

The version 1 JSON report groups the answers as follows.

| Fields | Meaning |
| --- | --- |
| `format`, `containerVersion`, `kind`, `abi`, `policy` | Input form, container version (`null` for source), straight-line program, control graph or template, image ABI and stored JIT policy. |
| `layout`, `parameter`, `prediction` | Logical layout, optional declaration with minimum and bound value, and optional rank projection. |
| `workers`, `blocks`, `calls` | Signatures, control successors, and links from sites to workers, source lines, generated symbols and optional local PIDs. |
| `locations` | `source` for source sites, `metadata` for display hints in the container, `unknown` for unavailable or inconsistent hints. Missing names and lines are `null`. |
| `regions`, `loans` | Storage and loan intervals. An unbound suffix has `count: null` and ends at the parameter. A dynamic read lists its reserved slice, offset register and window width. |
| `observation` | `null` unless a matching [rank dump](#inspecting-a-run) is supplied. |

## Inspecting a run

Set `LLVOS_TRACE=1` to see the selected policy on stderr.
`LLVOS_JIT_DUMP` takes an existing, writable directory on each node.
Use a new private directory per job. Files contain program logic and
may include bound arguments and placement.

```sh
dump=$(mktemp -d)
llvos-opt -O2 examples/llvm-worker.llo -o "$dump/optimized.bc"
LLVOS_TRACE=1 LLVOS_TIMING=1 LLVOS_JIT_DUMP="$dump" \
  mpiexec -n 3 llvos-lli --llvos-broadcast "$dump/optimized.bc"
ls "$dump"/rank-*.ll
llvos --inspect "$dump/optimized.bc" 3 0 --jit-dump "$dump"
llvos --inspect "$dump/optimized.bc" 3 0 --jit-dump "$dump" --json
```

Each rank writes `rank-N.before.ll` and `rank-N.after.ll` for the actual
native target. Its `rank-N.jit.json` records the image, rank, world size,
shared-domain leaders when discovered, JIT policy, kernel pipeline
and per-function observations. Supply the same program, binding, launch
settings and JIT policy to read it. The inspector checks that identity
and the generated symbols before showing the observations.

`before` and `after` count LLVM instructions. A `null` after count means
the definition disappeared. `inlinedInto` identifies direct calls removed
by `always-inline`. In this example `@range3` receives the inlined body
and `@worker3` remains available to `spawn`. In `profile.llo` only the
range uses the worker, so the separate definition disappears.
`pipelineApplied` reports which functions ran through the kernel passes.

These observations cover JIT preparation. Use [trace replay](#binding-a-boot-parameter)
to check the path executed and its completion. The
[measurements](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/ci.md#toolchain-measurements) separate
the per-rank phases from elapsed process and launcher time.
