# Checking MPI across virtual hosts

The [LLO 1 campaign](../tests/multihost.py) compares distributed CPU
runs against the Lean reference implementation. The two Linux guests
communicate over TCP, with separate filesystems and independent kernels.
The second guest runs the deployed binaries without Lean or LLVM tools.

## Build and replay

For a fresh, revision-bound qualification, follow the
[private VM job](ci.md#private-vm-qualification). The standalone driver
below also works during development.

The opt-in [driver](../scripts/test-apple-mpi.sh) uses the Apple `container`
CLI on an Apple Silicon Mac. The tested configuration used version 1.6.1,
Lean 4.36.0, Python 3.9 or later and two Debian trixie ARM64 guests.
Install LLVM 23.1.7 on the Mac for the checker and offline replay. The
driver checks the examples before building the guests. Allow
eight virtual CPUs, 10 GiB of guest memory and about 20 GiB of free disk.
The first build needs network access. The script checks the Lean and LLVM
archive hashes, pins the Debian image index, and uses the project's
[MPICH bootstrap](../scripts/build-mpich.sh).

On a Mac with spare memory and limited disk space, set
`LLVOS_VM_TMPFS=1` before running the driver or `bash scripts/ci.sh vm`.
This allocates 12 GiB to the builder and 3 GiB to the worker. The builder
unpacks the toolchains and builds under a memory-backed `/opt`. Test
executables use a separate memory-backed `/testwork`. The
container service, guest transfers, download cache and private evidence
still need disk space. Both modes use the same builds and checks.

Start the container service if needed. The following setup uses a dedicated
data directory. Leave an existing service's settings unchanged.

```sh
container system start --app-root "$PWD/build/multihost/apple" --enable-kernel-install
bash scripts/test-apple-mpi.sh qualification
```

Choose a fresh name for each run. The driver starts and stops only its two
guests. If you started the service solely for this test, you can stop the
idle service with `container system stop`. The driver keeps the Linux build
and CTest logs under `build/multihost/builds/qualification/`. The capture
directory holds `report.json` and the recorded `reverse.json` Trace.
Keep both private. The report includes host identifiers, input arguments,
outputs, tool versions, the source hashes and the deployment hashes.
Run offline verification from the same checkout with Lean and LLVM.
It does not need MPI or a running VM.

```sh
lake build llvos
capture=build/multihost/runs/qualification
python3 -B tests/multihost.py --replay "$capture"
```

## What the checks cover

The builder runs CTest and the three-rank benchmark before deploying the
runners. The [launcher](../tests/apple_mpi.py) starts Hydra proxies in
each guest. The driver checks host identities and compares hashes of the
proxy, MPI library, executable files and Images on both guests.

The 30 jobs exercise four paths.

* Six programs run from source on one rank and on two ranks across hosts.
  Only the leader reads the source with `--llvos-broadcast`. The same
  programs run as Images on two local ranks and on three ranks split 2+1.
  The examples cover [basic execution](../examples/llo1-step.llo),
  [mutable snapshots](../examples/llo1-reverse.llo),
  [loop ownership](../examples/llo1-carry.llo),
  [indirect reads](../examples/llo1-gather.llo),
  [reductions](../examples/llo1-reduce.llo) and
  [numeric conversions](../examples/llo1-parts.llo).
* Two [failure runs](../examples/llo1-wait.llo) change the order of waits.
  A failed wait leaves earlier committed array values intact.
* A per-rank source read fails when the second host lacks the source.
* Three runs share a [reverse kernel](../examples/llo1-reverse.llo).
  An Image records the Trace on a cold cache with placement `2,2,0`.
  The embedded program replays it with a warm cache, then rejects a
  modified input before execution. The driver checks input and output
  digests, the logical event sequence and a cache report from each rank.

The offline checker verifies the schedule and compares recorded output
with fresh reference runs. Runtime Trace replay happens during the live
campaign. The checker uses the source and saved records only.

For historical measurements and captures, use the
[previous campaign and its matching checkout](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/docs/multihost.md).
