module

public import LLVOS.SSA

@[expose] public section

namespace LLVOS
open Lean

/-- Each invocation computes one logical output index. The callee gets
    indexed read access and one result slot per mutable argument. No
    pointer or ownership token can escape into the arithmetic graph. -/
inductive SliceMode where
  | read | write | inout | add
  deriving DecidableEq, Repr, Inhabited, FromJson, ToJson

instance : ToString SliceMode where
  toString
    | .read => "read"
    | .write => "write"
    | .inout => "inout"
    | .add => "add"

structure SliceParam where
  mode : SliceMode
  ty : ScalarType
  /-- Row-major dimensions belong to the loan, never to the allocation. -/
  shape? : Option (Nat × Nat) := none
  deriving DecidableEq, Repr, Inhabited, FromJson, ToJson

def SliceParam.fits (p : SliceParam) (length : Nat) : Bool :=
  match p.shape? with
  | none => true
  | some (rows, cols) => rows > 0 && cols > 0 && length % cols == 0 && length / cols == rows

/-- Once both guards succeed, the row-major offset is inside the loan.
    As every allocation has fewer than 2^60 elements, the i64 product
    and sum used by the generated worker cannot wrap. -/
theorem SliceParam.offset_lt {p : SliceParam} {n rows cols row col : Nat}
    (decl : p.shape? = some (rows, cols)) (size : p.fits n = true)
    (hr : row < rows) (hc : col < cols) : row * cols + col < n := by
  simp only [fits, decl, Bool.and_eq_true, beq_iff_eq] at size
  have total := Nat.mod_add_div n cols
  rw [size.1.2, size.2, Nat.zero_add, Nat.mul_comm] at total
  calc
    _ < row * cols + cols := Nat.add_lt_add_left hc _
    _ = (row + 1) * cols := (Nat.succ_mul row cols).symm
    _ ≤ rows * cols := Nat.mul_le_mul_right cols hr
    _ = n := total

/-- The checked operations that can fail at a particular output lane.
    A zero divisor and an out-of-view address both stop before LLVM
    executes an invalid instruction. -/
inductive KernelEffect where
  | load (arg : Nat) (index : SSA.Value)
  | offset (arg : Nat) (right : Bool)
  | load2D (arg : Nat) (row col : SSA.Value)
  | udiv (x y : SSA.Value)
  | urem (x y : SSA.Value)
  deriving DecidableEq, Repr, FromJson, ToJson

structure SliceKernel where
  params : Array SliceParam
  uniform : Array ScalarType
  graph : SSA.Graph
  /-- Effectful destinations in block and instruction order. -/
  effects : Array (Nat × KernelEffect)
  /-- Return operands in output-parameter order, empty on other blocks. -/
  results : Array (Array SSA.Value)
  deriving DecidableEq, Repr, FromJson, ToJson

namespace SliceKernel

/-- For lane-relative reads, send only the intersection of a source
    shard and the destination shard extended by its required halo. -/
def relative (k : SliceKernel) (arg : Nat) : Bool :=
  k.effects.all fun (_, e) => match e with
    | .load j x => j != arg || x == .reg 0
    | .load2D j .. => j != arg
    | _ => true

def halo (k : SliceKernel) (arg : Nat) (right : Bool) : Bool :=
  k.effects.any (·.2 == .offset arg right)

/-- Bit 0 denotes an old-value read of an exclusive output. Bits 1–3
    select compact input storage and its left and right padding. -/
def access (k : SliceKernel) (i : Nat) : Nat :=
  let p := k.params[i]!
  if p.mode == .inout then 3 else
  if p.mode != .read || !k.relative i then 0 else
    2 + 4 * (k.halo i false).toNat + 8 * (k.halo i true).toNat

def outputs (k : SliceKernel) := k.params.filter (·.mode != .read)

/-- %index, the lengths and bases of all slices, then the uniform scalars. -/
def inputs (k : SliceKernel) : Array ScalarType :=
  Array.replicate (2 * k.params.size + 1) .i64 ++ k.uniform

/-- Bound both paths, so a non-terminating lane cannot strand its peers
    inside the agreement before publication. One unit per block visit. -/
def fuel := 1000000

end SliceKernel
end LLVOS
