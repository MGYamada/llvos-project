module

public import LLVOS.IR
public import LLVOS.Resource

@[expose] public section

namespace LLVOS

/-- A single namespace of pending tokens. Only the associated completion can
    release this operation's loans. No assumption about elapsed time is made. -/
inductive Completion where
  | group (target : Target)
  | request (source : String)
  | task (view : Slice)
  deriving Repr

structure Loan where
  view : Slice
  right : Right
  deriving Repr

def Loan.compatible (a b : Loan) : Bool :=
  a.view.region != b.view.region || a.view.stop ≤ b.view.first ||
  b.view.stop ≤ a.view.first || a.right.compatible b.right

theorem Loan.overlap_compatible (a b : Loan) (ok : a.compatible b = true)
    (same : a.view.region = b.view.region) (overlap₁ : a.view.first < b.view.stop)
    (overlap₂ : b.view.first < a.view.stop) :
    (a.right = .read ∧ b.right = .read) ∨
      ∃ g, a.right = .accumulate g ∧ b.right = .accumulate g := by
  simp [compatible, same, Nat.not_le.mpr overlap₁, Nat.not_le.mpr overlap₂] at ok
  exact (CoTangent.Borrow.compatible_iff ..).mp ok

theorem Loan.disjoint_compatible (a b : Loan) (h : a.view.stop ≤ b.view.first) :
    a.compatible b = true := by simp [compatible, h]

theorem Loan.task_blocks_window (v : Slice) (w : Loan)
    (same : v.region = w.view.region) (overlap₁ : v.first < w.view.stop)
    (overlap₂ : w.view.first < v.stop) : (Loan.mk v .write).compatible w = false := by
  simp [compatible, same, Nat.not_le.mpr overlap₁, Nat.not_le.mpr overlap₂,
    CoTangent.Borrow.write_exclusive]

/-- For any FinSystem placement, the parallel cotangent for a copied
    scalar agrees with the global sum, including colocated and idle ranks. -/
theorem cotangent_placement {S T : FinSystem} (φ : FinSystem.Placement S T)
    (delta : S.Node → UInt64) :
    CoTangent.pullbackCopy ((T.nodes.list ()).map fun rank =>
      CoTangent.pullbackCopy ((φ.fiber rank).map delta)) =
    CoTangent.pullbackCopy ((S.nodes.list ()).map delta) := by
  let groups := (T.nodes.list ()).map fun rank => (φ.fiber rank).map delta
  have h : groups.flatten.Perm ((S.nodes.list ()).map delta) := by
    simpa only [groups, List.flatMap_def, List.map_flatten, List.map_map, Function.comp_def] using φ.partition.map delta
  simpa only [groups, List.map_map, Function.comp_def] using CoTangent.i64_regroup groups _ h

end LLVOS
