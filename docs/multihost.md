# Checking MPI across virtual hosts

The [test workload](../examples/multihost.llo) runs five logical processes
on a variable number of MPI ranks. Place ranks 0 and 1 on one Linux kernel
and rank 2 on another. The same shared Window must reach one owner by direct
mapping and another by a message. A second region exercises MPI Put, two
overlapping additive loans, owner commits and MPI Get. Two asynchronous
exchanges share their input, finish in reverse order and supply an additive
update and a reduction. The expected printed values are **154 and 132**.

## Build and replay

For a fresh, revision-bound qualification, follow the
[private VM job](ci.md#private-vm-qualification). The standalone driver
below also works during development.

The opt-in [driver](../scripts/test-apple-mpi.sh) uses the Apple `container`
CLI on an Apple Silicon Mac. The tested configuration used version 1.6.1,
Lean 4.36.0, Python 3.9 or later and two Debian trixie ARM64 guests.
For suites 4 through 8, install LLVM 23.1.7 on the Mac as well. The host imports
the mixed LLVM workers for reference execution and offline replay. The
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
directory contains the input programs, rank files, PMPI records and
`report.json`. It includes host identifiers, process data and memory words.
Keep it private. Offline replay works without a VM or an MPI installation.
Suites 1 through 3 also work without an LLVM installation.

```sh
lake build llvos
capture=build/multihost/runs/qualification
python3 -B tests/multihost.py --replay "$capture"
.lake/build/bin/llvos --check-multihost-traces examples/multihost.llo 3 "$capture/multihost-2+1"
lake env lean --run examples/InspectHosts.lean "$capture/multihost-2+1"
.lake/build/bin/llvos --check-multihost-traces examples/shared.llo 2 "$capture/shared-1+1-budget" --rejected
```

The first guest builds MPICH 5.0.3 for MPI standard 5.0 with CH4/OFI and
links the LLVM 23.1.7 archives using `-DLLVOS_STATIC_LLVM=ON`. On GNU/Linux
the linker uses the host startup objects, GCC unwinder and shared
`libc++abi.so.1`. Debian supplies the latter in `libc++abi1-19`. This keeps
Lean's bundled C++ libraries from introducing a second exception handler.
The second guest runs without a compiler, a Lean installation or a separate
LLVM installation. The test checks the SHA-256 of each executable, `libmpi`
and the Hydra proxy on both guests before use.

[Hydra manual launch](../tests/apple_mpi.py) starts one MPI world through
two local `container exec` calls for its proxies. No SSH daemon or key is
required. Each guest has its own kernel, root disk, virtual interface and
shared-memory domain. The builder alone mounts the toolchain cache read-only.
The runner copies the executable to the other guest before launch.
Ranks start in a dedicated empty directory on each guest. The driver
checks it is still empty and retrieves rank files after the proxies exit.
There is no shared
application filesystem. The launcher and each proxy have a 60-second limit.

Both guests use `FI_PROVIDER=tcp` and `FI_TCP_IFACE=eth0`. A large
startup broadcast failed locally on the default MPICH path in this VM.
The test sets `MPIR_CVAR_CH4_CMA_ENABLE=0` on both guests. Shared Windows
remain enabled. This setting is specific to this test environment.

## Distributed input delivery

[Suite 8](../tests/multihost.py) runs 104 CPU jobs. The three new jobs
run [gradient descent](../examples/gradient-descent.llo),
[matrix multiplication](../examples/matmul.llo) and
[tensor contraction](../examples/tensor-contract.llo) with two ranks on
one guest and one rank on the other. Check the exact outputs, cross-host
contributions, slice inputs and redistributed outputs as well as replay.

Suite 7 retains all 91 jobs from suite 6 and adds ten more across two
Linux ARM64 guests.

* Two jobs assemble the ordinary worker separately, use `llvos-link`
  and `llvos-opt -O3`, then broadcast the resulting bitcode or run a
  linked executable. Both are checked against the original one-file
  program, including replay.
* Six jobs run [parameters.llo](../examples/parameters.llo) with two
  ranks on the first host and one on the second. Each input mode writes
  a private ORC cache on each host. All ranks must report a miss,
  a hit on the same binding, then a miss when the typed arguments
  change. Check each rank's saved ABI 11 argument vector.
* Two jobs run [device-split.llo](../examples/device-split.llo) **on
  CPUs** at `N=513` and `N=515`. A Window reads across the moving shard
  boundary after disjoint writes. Both outputs and the cross-host
  transfer protocol must agree with the reference and replay checks.

Four jobs from suite 6 use the
[profile loop](../examples/profile.llo) with two ranks on the builder
and one on the second host. They reuse one O2 bitcode file and one
linked executable at `N=256` and `N=512`. Each rank supplies the same
`--llvos-arg=N=VALUE`. The checks cover the block sums, cross-host
reads and replay of all four trace families with the recorded size.

The other 87 jobs come from suite 5, which keeps all 82 suite 4 jobs and adds five
2+1 jobs for [the mixed worker](../examples/llvm-worker.llo). Only the
first guest has the input. The test installs identical copies of the
`llvos-lli` driver and its sibling `llvos-run` on separate root disks. It
checks that each requested input path is absent on the second guest.

* `llvos-lli --llvos-broadcast` runs the source and then an O2 bitcode file.
  Both jobs must reproduce the reference output and four trace families.
* A missing file and a readable module with an invalid JIT policy each
  produce one rank-zero diagnostic and exit 2 within the job timeout.
  These jobs must have empty stdout and no trace files.
* A separate job runs a launcher linked from the optimized bitcode.
  The executable carries its own image and JIT policy.

For a cluster without shared storage, install the two executables and
their [runtime dependencies](toolchain.md#running-on-multiple-ranks) at
matching paths. Ensure rank zero can read the input. With a shared
filesystem use `llvos-lli --llvos-per-rank FILE` to require a readable copy
on every host and coordinate any lookup failure.

For mixed source, the guest running rank zero has the LLVM tools in
the directory selected at build time. The [local deployment test](../tests/lli_distributed.py)
also copies the two executables, puts an unrelated `llvos.llvm` file
in their parent directory and checks that rank zero still finds the
right tools. Receiving ranks run with an unusable `LLVM_CONFIG`.

## Recording another allocation

On an existing MPI allocation, relink the program with the current launcher.
Use the site's launcher to place the ranks and forward all four variables.
The following MPICH example assumes that both hosts can access the same
executable and a fresh private output directory. For separate disks, create
a local directory on every host and gather the files after termination.

```sh
llvos examples/multihost.llo -o build/multihost-example
capture=$(mktemp -d "$PWD/build/capture.XXXXXX")
export LLVOS_PROTOCOL_TRACE="$capture" LLVOS_WINDOW_TRACE="$capture"
export LLVOS_LIFETIME_TRACE="$capture" LLVOS_HOST_TRACE="$capture"
mpiexec -hosts nodeA:2,nodeB:1 -n 3 "$PWD/build/multihost-example"
llvos --check-multihost-traces examples/multihost.llo 3 "$capture"
```

A typical successful check prints

```text
verified 3 ranks on 2 hosts, cross-host exchange sends 4, Window sends 9, Gets 1, Puts 1, 3 finalizations
```

The check requires at least two distinct boots. An empty process fiber may
participate only in collectives. The summary reports point-to-point sends
and RMA origins separately so a host with no data traffic stays visible.
The [test runner](../tests/multihost.py) additionally checks the requested
placement, route counts, return codes and labeled output against `--run-ref`.
For the mixed program it independently reconstructs both directions of
the five-PID ring, each partial sum and every word before and after each
owner update from cyclic placement and the six-word split.

## What the checker establishes

[Launch.cpp](../native/Launch.cpp) includes host recording in the agreement
on capture flags before any conditional communicator split. One launch ID
links all streams. The opt-in `rank-R.llvhost` file has a versioned
`LLVOS_HOST_TRACE 1 N R ID` header, shared-domain array, checked image,
five UTF-8 byte records and a completion marker. The records contain
`MPI_Get_processor_name`, `gethostname`, the OS boot identifier, the first
line of `MPI_Get_library_version` and the configured `FI_PROVIDER`. The
runtime reads `/proc/sys/kernel/random/boot_id` on Linux or
`kern.bootsessionuuid` on macOS. A host profile requires a kernel ID.

* [Placement](../LLVOS/Host/Placement.lean) requires MPI names, OS names
  and boot IDs to induce the same partition. A shared domain may subdivide
  a kernel. A domain spanning two kernels is invalid. `alloc.shared` or
  a host byte limit requires domain discovery. Other jobs keep an empty
  domain array. The test also reads each
  guest's boot ID independently and checks which files originated there.
* The rank-to-host placement is a `FinSystem.Placement`. Its composition
  with the program placement visits every logical PID once, even when a
  host owns nonconsecutive ranks. `Placement.regroup` preserves every
  rank-local list element and its multiplicity.
* [Host.readRun](../LLVOS/Host/VerifyTrace.lean) binds the profiles to
  [FullRun](../LLVOS/Lifetime/Combined.lean). All four families agree on
  image, run, rank count and domains. The process plan and Window schedule
  are the ones used by the resource checker.
* `Run.exchange` requires a remote arrival for every logical edge crossing
  hosts and preserves the published value and unique endpoints.
  `Run.crossing` matches ordered peer queues, completed payloads and status
  headers, Window packets, collective signatures and World lifecycles.
  `Run.reduction` regroups observed PID/value pairs and rank partials by
  host. The unsigned 64-bit sum is the logical sum at PID zero.
* `Run.mapped` confines direct loads and stores to one kernel.
  [Window replay](window-traces.md) checks the domain, shared query,
  borrower, target, displacement, count, route, data and completion order.
  `Run.owner` uses `Window.Native.CheckedTrace.refines` to locate the
  CoTangent receipt keys at just the owner's host, each exactly once.
  The address includes the rank, region and offset, so two rank-local
  arenas can use the same offset without merging their receipts.
* `Run.shutdown` puts every rank in `draining 0` before finalization with
  only the JIT retained. [Lifetime replay](lifetime-traces.md) requires
  successful closure and an empty final ledger. `Attached.balanced`
  counts acquisitions and releases by host with rank-local identities.
  `Attached.rejected` requires a real veto, a second kernel and the
  initialization, drain, finalize and close sequence on every rank.

For a coordinated preparation failure, use `--rejected`. Lifetime and host
profiles must be complete. When process or Window records are present, each
enabled family must contain exactly one matching header per rank, with no
user events or success marker. Failures before image agreement and fatal
MPI failures do not produce a certified rejection.

## Candidate campaign

[Suite 4](../tests/multihost.py) retains the 77 jobs of suite 3 and adds
five runs across two kernels. Ranks are assigned to the first guest
before the second. The runner compares output per PID, replays the four
trace families and checks the following results.

| Program | Ranks | Expected result |
| --- | --- | --- |
| [Decision](../examples/decision.llo) | 2+2 | Placement `3,0,2,3,0` assigns PID 0 to rank 3 and no PID to rank 1. Sums 5, 10 and 20 give decisions 1, 1 and 0. Six receipts and six confirmations cross hosts. All four ranks synchronize three times. |
| [Subgroup](../examples/subgroup.llo) | 2+2 | Only ranks 3 and 0 synchronize. One receipt and its confirmation cross hosts. |
| [Feedback](../examples/feedback.llo) | 1+1 | Replicated sums 4 and 6 drive a loop back edge and an early exit. The bulk write yields 212. |
| [Floating stencil](../examples/jacobi-f64.llo) | 1+1 | The left neighbor of word 7 lives on the other guest. The result is binary64 8.5. |
| [LLVM worker](../examples/llvm-worker.llo) | 2+1 | The imported worker computes 0, 1 and 3 for the three PIDs and 20 for the bulk sum. One Window message crosses hosts. |

Suite 3 runs 77 jobs. Four of them exercise
floating-point traffic across two Linux kernels. The
[mixed-precision dot product](../examples/floating.llo) must print the
same bits for 40 and 34 at 1+1 and 2+1 ranks. A 31-PID
[PMPI probe](../tests/protocol_profile.py) checks the peer, order, width,
payload and completion of each exchange and butterfly stage in both
precisions. At 1+1 ranks, alternating owners require 15 cross-host sends
per reduction. At 2+1 ranks, the parity of each PID's set bits places
every pair on opposite hosts at all five strides. Each reduction sends
30 partial sums across hosts. Rank 2 owns PID 0 and rank 1 is idle.
Each guest keeps the same executable across all its layouts. The driver
removes both temporary copies after the last use and retains the hashes
and captures for replay.

Suite 2 retains the original 62 jobs and adds
11 CPU runs on two kernels. The same grid executable runs on 1+1 and
2+1 ranks. The number of cross-host sends falls from 14 to 4 as column
neighbors move together. Wrapping the two rows on 1+1 ranks gives 20 sends.
A separate program moves the reduction root to rank 2, leaves rank 1 idle
and checks a 40-byte host budget for ordinary memory.

The [split workload](../examples/split.llo) exercises both additive close
orders and runs with RMA disabled. For split and memory, the checker
expects [short fragments](llo.md#window-routes) to travel by message
starting with image 5. It checks the RMA-first policy for earlier images.
The multihost workload still forces remote Get and Put. For the 17-word shared
region, the largest host holds 80 bytes at 1+1 ranks and 112 bytes at
2+1. The same binary must pass at each exact limit and fail collectively
one byte below it. All ranks must finalize in both cases.

The report records each launch policy. Offline checking reconstructs the
policy from the suite and requires it to match the report. For an individual
replay, supply the same [launch policy](llo.md#launch-policy) to the CLI.
Suites 1, 2 and 3 remain available for offline replay. The
[qualification record](https://github.com/MGYamada/llvos-project/issues/5)
identifies the tested v0.1.0 commit.

## Measured CPU results

The following numbers describe the original suite and its earlier
executables. The candidate checksums are recorded separately.

On 2026-12-26, two Linux 6.18.35 aarch64 guests ran the same binary
across all six layouts below. The first 62-job campaign and its clean
rebuild produced these SHA-256 values on both guests.

| File | SHA-256 |
| --- | --- |
| `multihost.llo` executable | `a49428c973f29a405c41d75a31be6c4c5234923d2384ca63312ff385e013b543` |
| `libmpi.so.12` | `fd8347c8cd1523b36a8c0bab4b025b2709000d523f0c7a2c7f03da83df57fc1a` |
| `hydra_pmi_proxy` | `755a60f3f0c1be14e6a01830dc9f5e356f867a3921ed7a5430e18f9652ff9759` |

Counts are API observations. Mapped accesses
are loads or stores against a different rank in the same domain. All other
traffic columns count only operations crossing the boot partition.

| Ranks on A+B | Domain leaders | Mapped accesses | Exchange sends | Window sends | Gets | Puts | Finalized ranks |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1+0 | `[0]` | 0 | 0 | 0 | 0 | 0 | 1 |
| 2+0 | `[0,0]` | 4 | 0 | 0 | 0 | 0 | 2 |
| 1+1 | `[0,1]` | 0 | 8 | 11 | 2 | 2 | 2 |
| 2+1 | `[0,0,2]` | 4 | 4 | 9 | 1 | 1 | 3 |
| 1+2 | `[0,1,1]` | 2 | 8 | 14 | 3 | 2 | 3 |
| 4+3 | `[0,0,0,0,4,4,4]` | 3 | 4 | 13 | 1 | 0 | 7 |

In the 2+1 job, A owns PIDs `[0,3,1,4]` and B owns PID `[2]`.
The rank partials `[5,2,3]` give host sums 7 and 3. Moving rank 1 to B
changes the grouping to 5 and 5. The root receives 10 in both cases. The
nine inter-host Window sends in the 2+1 job comprise two shared-region
fallbacks and seven additive partials. Both overlapping additive loans
commit at the final close. Each word receives five logical contributions
from the first loan and one from the second. The receipt counts are 30 on
A and 6 on B. The two groups of six owner updates leave the ordinary
region at `[20,23,23,23,23,20]`.

| Outcome | Jobs | Rank executions | Check |
| --- | ---: | ---: | --- |
| Accepted on two kernels | 33 | 106 | Four families and reference output |
| Coordinated veto on two kernels | 6 | 14 | Exit 2, no user output, all ranks finalize |
| Same-kernel controls | 16 | 24 | Ordinary replay passes, host check refuses |
| Trace-disabled controls | 2 | 5 | Independent lifetime calls match the traced jobs |
| Injected discrepancies | 5 | 12 | Printed values match, replay rejects |

The 33 successful two-kernel jobs recorded 100 cross-host exchange sends,
45 Window data sends, 123 additive partial sends, 33 Gets and 11 Puts.
Their 106 ranks completed 304 nonblocking request slots. Including the
14 ranks in coordinated vetoes gives 120 checked MPI finalizations.
The independent PMPI comparisons matched 634 records in seven jobs.
The records include data and statuses as well as calls.

The original suite used 22 executables in 62 jobs. It includes an empty arena,
more ranks than contributors, reversed additive close order and a
65,537-word slice crossing the 65,536-word transfer limit. Forced shared
access works within one domain. Both guests reject a forced cross-domain
mapping. At a 64-byte arena limit with two ranks, the first needs 80 bytes
and vetoes while the other is ready. A late failure to bind a logical PID
also closes both Worlds.

Test-only PMPI probes check [resource calls](../tests/lifetime_probe.c),
[Window operations](../tests/mpi_probe.c) and
[exchange and reduction calls](../tests/protocol_probe.c). The negative
jobs change Put data, swap additive partials, swap exchange words, change
an unprinted reduction or falsify the second host's MPI main-thread flag.
[Ten offline corruptions](../tests/host_replay.py) exercise missing rank
records, inconsistent host names, boot IDs, domains, run IDs, finalization
and veto headers. The original files stay unchanged.

## Scope

These observations cover two virtual hosts on **one physical Mac**.
They provide evidence for the tested CPU programs and MPI configuration.
The proofs assume faithful instrumentation and decoding. Files and kernel
identifiers are unauthenticated. The provider string records configuration.
MPI chooses its internal paths. The checker makes no claim about physical
NIC traffic, hardware RDMA, MPI progress, unobserved memory effects, all
possible C++ executions or GPU memory. It does not require synchronized
clocks.
