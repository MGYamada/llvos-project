# Slice kernels

A slice kernel computes one result per output index. It can read any
element of each declared input slice. This supports dot products,
gathers and strided contractions without expressing individual loads as
Windows in `@boot`. Each argument declares its own borrow mode.

## Try the examples

Use a [native build](../README.md) on a CPU. The same source works in
the sequential interpreter, the MPI/ORC driver and a linked executable.

```sh
llvos --run-ref examples/matmul.llo 4
llvos --inspect examples/matmul.llo 4 0
llvos-as examples/matmul.llo -o matrix.bc
llvos-opt -O2 matrix.bc -o matrix-opt.bc
LLVOS_PLACEMENT=1,3,0,3,0 mpiexec -n 4 llvos-lli --llvos-broadcast matrix-opt.bc
llvos matrix-opt.bc -o matrix
mpiexec -n 2 ./matrix
mpiexec -n 3 llvos-lli examples/tensor-contract.llo
```

| Example | Output elements | Printed sums |
| --- | --- | --- |
| [Matrix product](../examples/matmul.llo) | `[22, 28, 49, 64]` | `f0x4064600000000000` (163) |
| [Tensor contraction](../examples/tensor-contract.llo) | `[22, 28, 58, 64]` and the updated gradient `[27, 34, 65, 72]` | `f0x4065800000000000` (172), `f0x4068c00000000000` (198) |

In the matrix example, the dot product uses the row and column computed
from the output index. Its reduction is the explicit loop in the kernel.
In the tensor example, a read view excludes a header. The two outputs
occupy disjoint parts of one allocation, with different physical owners.

### Solve a linear system

[Richardson iteration](../examples/richardson.llo) solves `4x + y = 6`
and `x + 3y = 7`. Two floating windows add the diagonal corrections to
an all-ones matrix. A slice kernel reads each row and computes the next
iterate and squared residuals. The boot loop exchanges the input and
output regions with two `phi` instructions. After `reduce.fadd double %r on all`
it releases the field and takes the square root of the uniform register.

```sh
mpiexec -n 4 llvos-lli examples/richardson.llo --llvos-arg=rate=0.25 --llvos-arg=tol=1e-6
```

The four outputs are the number of updates, residual norm, `x` and `y`.
With the arguments above the loop stops after 17 updates. The residual
norm is about 5.82 × 10⁻⁷ and the solution is approximately
`(1.00000013, 1.99999979)`. The example stops after 100 updates even if
the chosen parameters do not converge.

## Signature and indexing

```llvm
define kernel @scaled(read double %src, write double %dst, add double %grad, double %alpha) {
  %x = load double %src, %index
  %y = fmul double %x, %alpha
  store double %y to %dst
  accumulate double %x to %grad
  ret void
}
```

Given suitable live views and a uniform `double` register `%rate`, launch
the kernel in a boot block.

```llvm
  %ticket = launch @scaled(%x, %y, %d, %rate)
  wait %ticket
```

* Declare the type and mode once in the kernel signature. Pass slice
  names in declaration order, followed by the scalar operands.
  Each slice has type `i64`, `float` or `double`. Inputs may have different
  lengths. Supply at least one mutable argument. All outputs have equal length.
* Each scalar can be a literal or a dominating uniform register, including
  a [boot parameter](control.md#boot-parameters). Every invocation captures
  all these values again, including on a loop back edge.
* `%index` is the zero-based relative output index. In a view of length
  `L` it ranges over `[0, L)`. Every slice has `.len` and `.base` registers
  in element units. For a split at 4 in an eight-element region, a launch
  writing the right slice has indices 0–3 and `%dst.base` equal to 4.
  Compute `%i = add i64 %dst.base, %index` for the absolute index.
* `load.offset TYPE %src, -1` and `load.offset TYPE %src, 1` read an
  adjacent element of a `read` slice, with zero beyond the slice ends.
  A same-index or adjacent read can be served by local fragments and
  their required halo. General indexed reads can require a full replica.
* `load TYPE %src, OFFSET` accepts an `i64` literal or register. The
  offset must be below `%src.len`. There are no raw pointers or implicit
  reads outside the declared view.
* Use [scalar operations and control flow](control.md#boot-blocks-and-runtime-values)
  with typed `phi`, comparisons and branches. The kernel also accepts
  checked `udiv i64` and `urem i64` with dynamic divisors. Each return
  block must supply every mutable result exactly once immediately before
  `ret void`. The order of these result statements is immaterial.
* Each output statement targets the current `%index`. Arbitrary scatter,
  atomic operations, external calls and communication inside the kernel
  are outside this interface. Compute a reduction over the input elements
  inside one lane when several input elements contribute to one output.

## Two-dimensional indexing

Declare a row-major shape on the kernel parameter. The launch passes the
ordinary slice. For example, to transpose a 2-by-4 input, use

```llvm
define kernel @transpose(read double %a shape [2, 4], write double %b shape [4, 2]) {
  %x = load double %a, [%b.col, %b.row]
  store double %x to %b
  ret void
}
```

Both dimensions must be positive integer literals. Their product must
fit the region limit and match the length of the supplied slice, including
after binding a boot parameter. A shaped `write` or `add` parameter provides
`%b.row` and `%b.col` from its own column count and the relative `%index`.
The ordinary flat load remains available.

A two-dimensional load checks both coordinates as unsigned `i64` before
forming the linear offset. On the input above, `[0, 4]` fails at column 4
even though flat index 4 is valid. Shapes leave the contiguous loan,
placement and eight-byte slot size unchanged. See
[matmul-2d.llo](../examples/matmul-2d.llo) for a rectangular product.

## Ownership and publication

| Mode | Permitted operation | Access to overlapping ranges while live |
| --- | --- | --- |
| `read` | Indexed `load` | Other readers |
| `write` | `store TYPE VALUE to %dst` | Exclusive |
| `inout` | Load the current element at `%index`, then store its replacement | Exclusive |
| `add` | `accumulate TYPE VALUE to %dst` | Other kernel additions in the same epoch |

The call acquires one loan per slice. A single `wait` returns them as a
group. A read and a write may refer to disjoint views of the same
allocation. Passing the same region to a read and a write conflicts.
Wait for the ticket before releasing or merging a borrowed owner.

A `write` replaces the old element. An `add` supplies one delta per output
index. Only the destination owner adds it to the old element. Integer
addition wraps modulo 2^64. Floating addition rounds in the element's
precision under the [floating-point rules](llo.md#floating-point-values).
Multiple overlapping additions commit at the last participating wait,
in dynamic launch order and then argument order. An earlier wait leaves
its ranges reserved until that point. A [scalar additive window](llo.md#cotangent-accumulation)
and a kernel additive argument use separate epochs. Finish one before
using the other over an overlapping range.

## Execution and failure

The [CPU adapter](../native/Slice.cpp) assigns each lane to the owner of
the first mutable argument. For same-index and adjacent reads the
runtime transfers only required fragments and halos, taking the logical
slice bounds into account. More general reads can broadcast input
fragments in logical order in chunks of at most 65,536 words. For these
reads a rank with work keeps a dense local copy, while idle ranks use a
bounded receive buffer. Each scalar occupies an eight-byte slot.

The generated [LLVM function](../LLVOS/Kernel/Emit.lean) checks every load
and divisor before performing the operation. Each lane has a limit of
1,000,000 basic-block visits. All ranks agree on the lowest failing lane
before publishing any result from the launch. On a failure the driver
reports the lane and cause, discards pending results and exits with
status 2. Output from earlier completed operations can already be visible.
The [reference evaluator](../LLVOS/Kernel/Reference.lean) checks the same
conditions independently.

Results stay packed on their owning ranks until `wait`. Only a secondary
output whose shard layout differs from the first requires redistribution.
Temporary snapshots, staging buffers and MPI storage are outside the
[arena budgets](llo.md#launch-policy). The current backend executes these
kernels on CPUs. The offline device emitter rejects unsupported kernels.

## Inspection and replay

`llvos --inspect FILE SIZE RANK` shows the signature, source line when
available, assigned PIDs, loans and `@sliceN` symbol. In JSON a kernel
call has `operation` equal to `kernel`, a null `worker` and a `kernel`
object with `name`, `params` and a `uniform` array of scalar types. Optional call names do not
participate in admission. [JIT observations](toolchain.md#inspecting-a-distributed-program)
include the pass activity on the generated function.

[Combined replay](window-traces.md) compares the individual read payloads,
per-lane outputs, published owner words and loan lifetimes, including on
ranks with no logical PIDs. [The native tests](../tests/slices.py) check
every matrix and tensor element, exercise both return paths of a mixed-type
kernel with a signaling NaN and negative zero, mutate captured payloads
and verify coordinated rejection.
