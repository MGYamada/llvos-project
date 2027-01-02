# Distributed GPU memory in LLVOS

> Historical design and [source snapshot](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096).
> For the current compiler, see [LLO 1 on LLVM and MPI](llo1-llvm.md).

This document describes the long-term goal. The [v0.1.0 plan](v0.1.0.md)
first implements the entire model with CPU allocations, host tasks, MPI and
shared memory. See the [offline tool guide](device-codegen.md) for the
implemented code generation, ownership proofs and synthetic event checks.

## Release boundary

**v0.1.x stays CPU-only.** Development, CI and release checks exclude
physical device discovery, CUDA context creation and kernel execution
on local and remote GPUs. CPU reference execution, proofs, replay,
LLVM verification, PTX and Tile IR generation and offline assembly are
permitted. Label their results as offline.

**v0.2.0 requires real NVIDIA A100 evidence.** Keep
[#42](https://github.com/MGYamada/llvos-project/issues/42) open until the
required NVPTX runs pass on one and two A100s. Include a fill, absolute
indices, a partial block, an empty shard, two disjoint writers, matching
waits, rejected stale events and a Window spanning a moving boundary.
Check rejection on insufficient capacity or missing routes. Attach the
revision, commands, hardware and tool versions, actual route, transfer
records, output comparisons and replay logs. A CPU fallback, a skipped
test, a simulated receipt or a compiled artifact leaves this gate open.

The [LLO 2 migration policy](llo-2.ja.md) preserves the absolute logical
indices required by #42. The kernel computes each one as `%dst.base`
plus the slice-relative `%index`. Changing the MPI partition or the GPU
block size must leave the result unchanged. Compare the same LLO 2 program
on the CPU reference, native CPU and required NVPTX paths. Capture fresh
traces for each run with the matching generation of the replay tools.

## Goal and observable behavior

The goal is to use the combined, available memory of many GPUs as one large
distributed memory. A tensor, graph or other region can exceed a single
device's capacity. Its users address logical ranges. The runtime owns
placement, splitting, synchronization and movement. Code can request locality
or inspect the cost of an access. A program must be able to distinguish an
unavailable mandatory capability from a slower permitted route.

The first consistency model uses exclusive ownership, shared reads,
group-scoped cotangent accumulation and explicit completion. LLVOS makes no assumption of cluster-wide cache
coherence, transparent fault handling or a universally dereferenceable CUDA
pointer. The long-term target is a partitioned global address space with
verified loans and computation placed near the owning shards.

## A region and its placement

Let S be the logical FinSystem and T the physical communication system. A
placement φ from S to T maps processes to ranks and logical channels to
paths. The fiber over a rank is the list of local logical processes. A device
inventory attaches devices, contexts, memory budgets and capabilities to
ranks. Deduplicate shared devices by stable physical or partition identity.
Two ranks seeing the same GPU do not double the capacity.

A region is identified by an allocation ID, a generation and a logical length
L in bytes. Its location map partitions [0,L) into ordered nonempty shards.
Each shard records a logical start and length, owning node, allocation and
local byte offset. The union of primary shards must cover the region exactly
once. Their backing ranges must be in bounds and must not collide. Accounting
includes runtime scratch space, registration and staging budgets. Replicas
and mirrors consume capacity without extending L.

A request (region, generation, offset, length, access) intersects the shard
intervals. Each nonempty intersection becomes a local offset and length plus
its owner and a route. Preserve the original logical order. Reject stale
generations, invalid arithmetic, out-of-bounds ranges and insufficient
capacity before issuing work. An empty range at L is permitted. Check width
and alignment before converting to native pointers, CUDA sizes or MPI counts.

For example, two GPUs each contribute 8 GiB. A contiguous 4 GiB read starting
at logical offset 6 GiB crosses the boundary.

| Logical range | Owner | Device-local range |
| --- | --- | --- |
| [6,8) GiB | GPU A | [6,8) GiB |
| [8,10) GiB | GPU B | [0,2) GiB |

A read-only window over that range has two fragments. A write loan must
succeed for both or for neither. Plan the full request before publishing any
capability. Acquire reservations in a deterministic order and roll back partial
reservations on failure. A later migration drains affected loans, updates the
location map and invalidates stale mappings before admitting new operations.

## A window follows placement

A logical Window carries a region generation, bounds, borrower, rights, epoch
and outstanding obligations. Resolve it per fragment, including the access
direction. Choose the first available implementation satisfying the requested
semantics. A job may forbid staging or require a specific capability.

| Condition | Candidate realization | Obligations |
| --- | --- | --- |
| Same rank and accessible device context | Borrowed process-local device view | Respect ranges and stream ordering. No MPI window or IPC handle. |
| Different ranks on one host with compatible export and import | CUDA IPC or VMM mapping | Exchange a portable handle, import locally and close imports before freeing the export. |
| Operation and memory kinds supported by this MPI transport | MPI RMA over existing storage | Agree on the participant group, create the window collectively and track completion and visibility. |
| Device point-to-point support | Request and reply with device buffers | Match peers, drive progress and retain both buffers. |
| Host staging permitted | Explicit pinned copies and messages | Retain copies through the last dependent operation. Version and invalidate any mirror. |
| No admissible route | Fail during coordinated preparation | Tell the user what capability was required. |

Same-rank access still requires a compatible device and context. Same-host
access across processes requires a valid mapping. Do not exchange a raw device
pointer. The [CUDA IPC guide](https://docs.nvidia.com/cuda/cuda-programming-guide/04-special-topics/inter-process-communication.html)
distinguishes legacy Linux IPC and VMM shareable handles. Importing a handle
can expose a larger allocation than the borrowed slice. Restrict exports to
trusted peers and purpose-allocated storage.

If an MPI backend is selected, the baseline is to allocate device memory
explicitly, then lend it through `borrow.window` and use `MPI_Win_create` only
where supported. The [MPI 5.0 allocation-kind key](https://www.mpi-forum.org/docs/mpi-5.0/mpi50-report/node281.htm)
describes supported memory kinds. It cannot direct `MPI_Win_allocate` to a GPU.
A dynamic window with explicit attachment needs a separate contract.

Capability evidence is specific to the implementation, version, transport,
operation, memory kinds and participating devices. For example,
[Open MPI's CUDA matrix](https://docs.open-mpi.org/en/main/tuning-apps/accelerators/cuda.html)
distinguishes Get and Put from Accumulate and further restricts UCX RMA.
[Intel MPI documents windows over device storage](https://www.intel.com/content/www/us/en/docs/mpi-library/developer-reference-linux/2021-13/gpu-buffers-support.html).
The MPICH [GPU RMA discussion](https://github.com/pmodels/mpich/pull/7695)
and [mirror proposal](https://github.com/pmodels/mpich/pull/8245) motivate
testing fallback paths. These examples do not change the MPI 5.0 requirement.

Report the backend LLVOS selected separately from any independently measured
hardware transport. An accepted device pointer proves neither network RDMA
nor absence of target CPU work. Default unknown capabilities to unavailable.
All ranks that share a collective object must agree on its creation and
destruction, including ranks that expose zero bytes.

## Completion and visibility

A token identifies the operation, generation, affected ranges, held rights
and a completion predicate. A token can return its particular loans once.
Keep the operation alive if its external handle is lost. A failed operation
does not grant a successful result or make a buffer safe for reuse.

* A kernel launch reserves the affected ranges through a fresh recorded event
  on its stream. A successful query or wait on that event can return those
  loans. An unrelated event, an unrecorded event or a reused event generation
  cannot. See the [CUDA event API](https://docs.nvidia.com/cuda/cuda-runtime-api/group__CUDART__EVENT.html).
* A nonblocking send holds a read loan and a receive holds an exclusive loan.
  The MPI library itself is a borrower. Keep producer events, pinned copies,
  requests and consumer events ordered even when MPI makes internal copies.
* RMA origin completion may free the origin buffer. Remote completion,
  local visibility, epoch closure and window destruction have their own
  conditions. Await all relevant conditions before returning the owner's
  access. A local request wait alone cannot discharge them.
* Progress must remain possible while kernels run. Poll CUDA events and MPI
  operations where appropriate. Avoid kernels that monopolize resources
  needed for progress or spin waiting for the same communication. Stream
  enqueue extensions require a separate, tested contract.

## The transpose of a read

The GPU implementation will inherit the CPU [accumulation mode](llo.md#cotangent-accumulation)
and its [shared Lean contract](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/CoTangent/Borrow.lean). Many writers may
contribute to the same range in the same epoch. Neither local kernel
completion nor closing a single handle publishes a partial value.

For a gather y[i] = x[index[i]], its additive transpose sends every
contribution back to its owner. Repeated indices require a reduction. A Get
capability gives no evidence of remote atomic support. The default plan packs
contributions with logical indices, sends them to owners and executes the
owner's addition kernel once the epoch's contributors have finished. Publish
results only after the reduction event completes. Local contributors follow
the same rule. Define a stable accumulation order where reproducibility is
required. An atomic fast path would need its own capability and numerical
contract.

## Acceptance sequence

1. Place two virtual processes on one rank and GPU. Split a device region
   into disjoint loans. Launch a writer on each. Reject an overlapping window
   while its producer is live. Waiting for the other producer must still fail.
   Waiting for the correct event permits a window while the disjoint writer
   continues. The local realization needs no MPI data transfer.
2. Partition one logical region across two GPUs. Resolve a crossing borrow,
   verify offsets, forward data and check a transpose with repeated indices.
   Exercise insufficient capacity and forbid a partial grant on conflict.
3. Compare host, staged and device-buffer exchange on validated hardware.
   Record which routes LLVOS chose and what the hardware test actually
   measured. Include configurations where RMA and IPC are unavailable.
4. Run a working set larger than any single device, verify against a streamed
   reference and account for peak host and device bytes. No full host replica
   may be required. Measure locality, transferred bytes and overlap separately.

This is a design target. See the [implementation status](https://github.com/MGYamada/llvos-project/blob/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096/README.md) for
what can currently be compiled, interpreted and run on hardware.
