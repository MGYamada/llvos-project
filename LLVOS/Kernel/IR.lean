module

public import LLVOS.SSA

@[expose] public section

namespace LLVOS
open Lean

/-- Each invocation computes one logical output index. The callee gets
    indexed read access and one result slot per mutable argument. No
    pointer or ownership token can escape into the arithmetic graph. -/
inductive SliceMode where
  | read | write | add
  deriving DecidableEq, Repr, Inhabited, FromJson, ToJson

instance : ToString SliceMode where
  toString
    | .read => "read"
    | .write => "write"
    | .add => "add"

structure SliceParam where
  mode : SliceMode
  ty : ScalarType
  deriving DecidableEq, Repr, Inhabited, FromJson, ToJson

/-- The checked operations that can fail at a particular output lane.
    A zero divisor and an out-of-view address both stop before LLVM
    executes an invalid instruction. -/
inductive KernelEffect where
  | load (arg : Nat) (index : SSA.Value)
  | udiv (x y : SSA.Value)
  | urem (x y : SSA.Value)
  deriving DecidableEq, Repr, FromJson, ToJson

structure SliceKernel where
  params : Array SliceParam
  uniform : Option ScalarType
  graph : SSA.Graph
  /-- Effectful destinations in block and instruction order. -/
  effects : Array (Nat × KernelEffect)
  /-- Return operands in output-parameter order, empty on other blocks. -/
  results : Array (Array SSA.Value)
  deriving DecidableEq, Repr, FromJson, ToJson

namespace SliceKernel

def outputs (k : SliceKernel) := k.params.filter (·.mode != .read)

/-- %index, the length of each slice, then the optional scalar. -/
def inputs (k : SliceKernel) : Array ScalarType :=
  Array.replicate (k.params.size + 1) .i64 ++ k.uniform.toArray

/-- Bound both paths, so a non-terminating lane cannot strand its peers
    inside the agreement before publication. One unit per block visit. -/
def fuel := 1000000

end SliceKernel
end LLVOS
