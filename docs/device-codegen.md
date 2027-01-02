# Offline code generation and device contracts

> Historical design and [source snapshot](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096).
> For the current compiler, see [LLO 1 on LLVM and MPI](llo1-llvm.md).

**v0.1.x is CPU-only.** No device inventory, driver, context, stream
or physical GPU is needed or accessed by these commands. Development,
CI and qualification in this series exclude GPU access on other hosts
too. Use `--llvos-backend=cpu` to make the execution path explicit.
Requiring `nvptx` or `tile` on a distributed launch fails collectively
before execution. There is no successful fallback.

[Issue #42](https://github.com/MGYamada/llvos-project/issues/42) requires
real one- and two-A100 runs for v0.2.0. Generated code, CPU comparisons
and replay of modeled events leave that gate open. The
[long-term design](distributed-gpu-memory.md) describes hardware route
selection. [Issue #43](https://github.com/MGYamada/llvos-project/issues/43)
tracks the subsequent tiled computation milestone.

## v0.2.0 Colab smoke test

[Open in Colab](https://colab.research.google.com/github/MGYamada/llvos-project/blob/main/notebooks/ptx-smoke-test.ipynb)
or [inspect the notebook](../notebooks/ptx-smoke-test.ipynb) first.
This is a manual test for **v0.2.0 development only**. Choose a GPU runtime
with compute capability 8.0 or higher (preferably an A100), review the
cells and select **Runtime → Run all**. The last cell uses the CUDA Driver
API on GPU 0. A CPU runtime or T4 cannot run the bundled `sm_80` PTX.
No package installation, uploads or repository checkout are needed.

The notebook contains PTX, its manifest and the two CPU results for
[`device.llo` at `00a08d7`](https://github.com/MGYamada/llvos-project/blob/00a08d7817ee6f253d94510c6aea209e25fb05fc/examples/device.llo).
The `COMMANDS` in the first code cell reproduce these inputs offline at
that revision. The GPU writes a constant, then absolute indices, and
squares the values. The host checks every word and the guard areas. It
sums the returned squares for 513 elements, first in one span and then
in spans of 257 and 256 on the same GPU. Both sums must equal **44870400**.

Colab downloads `llvos-ptx-smoke.json` on success. On failure, open
**Files** to retrieve the report before disconnecting. It records the
emitter revision, hashes, device, driver, launch sizes and comparisons.
Review it before sharing. This checks standalone kernels emitted from
LLO 1. It leaves the LLO 2 runtime, event replay and one- and two-A100
acceptance tests in [#42](https://github.com/MGYamada/llvos-project/issues/42)
open.

## Try the CPU reference and both emitters

After the [native build](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/README.md#build-the-native-compiler-and-runtime),
use the LLVOS commands from `build/native/bin`. The configured LLVM
23.1.7 must include the NVPTX backend for PTX output.

```sh
work=$(mktemp -d)
llvos-opt -O2 examples/device.llo -o "$work/job.bc"
llvos --run-ref "$work/job.bc" 2 --llvos-arg=N=513
mpiexec -n 2 llvos-lli --llvos-backend=cpu --llvos-broadcast \
  --llvos-arg=N=513 "$work/job.bc"
llvos --emit-device-plan "$work/job.bc" 2 0 --llvos-arg=N=513 > "$work/plan.json"
llvos --emit-device-llvm "$work/job.bc" --llvos-arg=N=513 > "$work/device.ll"
llvos --emit-ptx "$work/job.bc" --llvos-arg=N=513 -o "$work/device.ptx"
llvos --emit-tile "$work/job.bc" --llvos-arg=N=513 -o "$work/device.tileir"
```

[The program](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/device.llo) writes the absolute index, waits,
squares each input through `i64 element %x`, waits again and sums a read
Window. Both CPU paths return 44870400. The first rank owns 257 words
and needs two groups per entry, with 255 inactive lanes in the last.
The other rank owns 256 words starting at index 257. With `N=1` and three
ranks, two ranks have empty projections and no device calls.

PTX and Tile IR outputs each have a `.json` sidecar with the artifact
length, version, target, architecture, kernel symbols, argument order,
rights, widths, mask and tool requirements. Keep both files together.
The source and equivalent distributed bitcode generate the same entries.
The launch plan separately binds extents, placement and scalar arguments.

## Kernel interface

Each entry processes one contiguous local span of 64-bit words. The
caller must offset each pointer by the corresponding `packedByte` in
its own allocation. Use one dimension, 256 elements per group and
`ceil(count / 256)` groups. The plan rejects a count requiring more than
2^31 − 1 groups. Empty spans do not create events.

| Entry | Parameters in order | Meaning |
| --- | --- | --- |
| `llvos_fill_ID` | `out, count, start, stride` | Write `worker(start + i * stride)`. For `%index` use the absolute first element and stride 1. A uniform fill uses stride 0. |
| `llvos_map_ID` | `out, count, input` | Read `input[i]` and write `worker(input[i])` into a distinct region. The read loan survives until the task wait. |

All pointer and scalar slots are 64 bits. The checked worker has one
`i64` argument and one `i64` result. A lane with offset `i >= count`
performs no load or store. The [NVPTX module](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Device.lean)
uses a guarded branch and GPU global-memory pointers. It contains
the admitted worker code and wrappers. MPI and the rank entry remain
on the host.

The [Tile IR writer](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Tile.lean) produces
[NVIDIA Tile IR bytecode 13.2](https://docs.nvidia.com/cuda/tile-ir/13.2/sections/bytecode.html)
directly. Tile loads and stores use element masks. A load's token feeds
the dependent store. A token establishes no host completion. Integer
operations wrap at the declared width. For an
[ordinary LLVM worker](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/device-llvm.llo) Tile emission accepts
one straight-line return block, including narrow integer operations,
comparisons, casts and selects. NVPTX also accepts checked integer graphs
such as [triangular](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/llvm-worker.llo). Unsupported graph
shapes, floating workers, halo reads and multi-input kernels outside
the indicated subset return a diagnostic. CPU launch support is broader.

## Plans and event replay

`llvos --emit-device-plan FILE SIZE RANK` emits version 1 JSON. Repeat
the same `--llvos-arg` values and placement for replay. A simple straight
block is projected without evaluating elements. For dynamic control,
worker arguments or read offsets, LLVOS checks the worker subset,
configured host limits, routes and rank grid sizes across all reachable
blocks before running the CPU reference to obtain a concrete path.
An untaken launch has an entry in `kernels` and no dispatch in `steps`.
`referencePath` records this choice. That path has the reference
interpreter's computation and memory cost. The command assumes one
shared-memory domain, as in offline host projection. The `program`
field contains the canonical image including argument bindings. Keep
plans private when the program or inputs are sensitive.

* `steps` contains the ordered memory operations. Every nonempty launch
  call has its kernel, scalar values, group count, inactive lane count,
  generation-scoped loans and event. `firstByte` is logical and
  `packedByte` is rank-local. Both are relative to the region.
* `windows`, `controls` and `transfers` are the same checked host
  schedule used by the CPU. They describe required routes. Hardware
  transport and staging costs remain unmeasured.
* `deviceSlot`, `context`, `stream` and `event` are logical identifiers
  within the offline plan. One ticket can own several events. A wait
  expects one receipt per nonempty call, in the listed order. No receipt
  is needed for an empty rank.

For a **synthetic** positive test, construct a file with the original
plan and an ordered receipt array.

```sh
python3 - "$work/plan.json" "$work/events.json" <<'PY'
import json, sys
with open(sys.argv[1]) as stream:
    plan = json.load(stream)
receipts = [
    dict(step=s["step"], receipt=dict(stamp=e, recorded=True, completed=True,
                                      visible=True, mpiComplete=True))
    for s in plan["steps"] if s["kind"] == "wait" for e in s["events"]
]
with open(sys.argv[2], "w") as stream:
    json.dump(dict(plan=plan, receipts=receipts), stream)
PY
llvos --check-device-trace "$work/job.bc" 2 0 "$work/events.json" --llvos-arg=N=513
```

Changing the program, placement, a packed address, transfer order or
release point changes the plan. Changing a receipt's rank, context,
device slot, stream, region, generation, ticket, event, wait step or
readiness causes rejection. This checks consistency of the supplied
record. It cannot establish that a driver recorded the events or that
a device completed work.

In [device-split.llo](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/examples/device-split.llo), the right writer
returns before the left. A read of the right range succeeds while the
left writer is live. A read of the left range at that point requires
`wait %a`. On two ranks the six-word Window beginning at 254 has pieces
of 3 and 3 for `N=513` and 4 and 2 for `N=515`. The two printed values
remain 768 and 1292. [The tests](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/device_plan.py) check both CPU
paths, native trace replay, invalid waits, premature reuse, owner
placement and route and capacity vetoes.

## Offline assembly

When the offline compiler tools are available, copy the PTX and Tile
files **and both manifests** to that CPU host. Set `CUDA_BIN` to the
directory containing `ptxas`, `tileirdisasm` and `tileiras`. The
[verification script](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/scripts/verify_device_codegen.py) accepts an
explicit directory. It disassembles the Tile program, checks entry
names and memory operations, assembles both inputs for `sm_80` and
records versions and SHA-256 digests of the inputs and CUDA objects.
It performs no hardware discovery, driver JIT or launch.

```sh
python3 -B scripts/verify_device_codegen.py --cuda-bin "$CUDA_BIN" \
  "$work/device.ptx" "$work/device.tileir" > "$work/offline.json"
```

The normal [CPU tests](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/targets.py) need no NVIDIA installation.
They check the notebook's embedded inputs and guard comparisons offline.
They never run its driver or report cells. They also verify LLVM IR,
inspect PTX and use an independent
[bytecode reader](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/tile_ir.py) to evaluate individual Tile lanes
on the CPU, including partial groups, overflow and signed narrow inputs.

## Cross-target host objects

```sh
llvos --emit-object examples/hello.llo 3 1 \
  --target aarch64-unknown-linux-gnu -o "$work/rank.o"
llvos --emit-object examples/hello.llo 3 1 \
  --target x86_64-unknown-linux-gnu -o "$work/rank-x86.o"
```

This exports one specialized, position-independent `llvos_entry` object
and `rank.o.json`. It requires compatible 64-bit host callbacks and MPI
5.0. Use the target system's compiler, linker and sysroot. The minimal
[callback harness](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/tests/rank_object.c) works only for this example
and projection. Run `cc tests/rank_object.c "$work/rank.o" -o "$work/check"`
and `"$work/check"` on a matching Linux ARM64 host.

| Target | Object | Validation |
| --- | --- | --- |
| `arm64-apple-macosx` | Mach-O with deployment target 11.0 | Header, native link and callback execution on macOS ARM64 |
| `aarch64-unknown-linux-gnu` | ELF AArch64 | Header, native link and callback execution on Linux ARM64 |
| `x86_64-unknown-linux-gnu` | ELF x86-64 | Object header in CTest. Linked callback harness under QEMU on Linux ARM64 |

For an independent cross-check, generate both Linux objects on macOS,
then copy the objects and `tests/rank_object.c` to a Linux ARM64 host.
With GCC 14, a static x86-64 cross toolchain and QEMU user mode, run

```sh
cc tests/rank_object.c rank.o -o check-arm64
./check-arm64
x86_64-linux-gnu-gcc -static tests/rank_object.c rank-x86.o -o check-x86
qemu-x86_64 ./check-x86
```

Both checks must return zero. These calls exercise the spawn and wait
ABI only. Execution under QEMU leaves
native x86-64 and its MPI runtime unqualified.

## Proof boundary

[The Lean proof](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Device/Ownership.lean) composes nested
sub-loans, checks compatibility at each split and preserves the source
owner of every accessed byte. A pending write excludes conflicting
parent access. The active lane index is unique, covers every requested
word and respects nonzero offsets and byte widths. The proof relates
the packed task rows to the Window layout. [The event contract](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/LLVOS/Device/Contract.lean)
requires a matching stamp and all four readiness flags. A successful
join restores the original loan and cannot consume the same pending
event again. The audit is in [Audit.lean](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/proofs/Audit.lean).

These statements concern the checked model, including its assumptions
about event reports. They do not verify compiler lowering, native ABI
calls, MPI progress, CUDA visibility, the vendor assembler or hardware
execution. Tensor MMA, split-K reduction and multi-GPU transport remain
future work.
