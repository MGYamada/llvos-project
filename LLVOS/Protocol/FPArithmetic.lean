module

public import LLVOS.Butterfly

@[expose] public section

namespace LLVOS.Protocol.Native

/-- One arithmetic event at the surviving (left) logical PID. The order
    of the operands matters, as do their exact floating-point bits. -/
structure FPAddition where
  stride : Nat
  left : Nat
  right : Nat
  x : UInt64
  y : UInt64
  result : UInt64
  deriving DecidableEq, Repr

def fpStagePair (add : UInt64 → UInt64 → UInt64) (row : Array UInt64)
    (k : Nat) (i : Fin (row.size / 2)) : FPAddition :=
  let x := row[2*i.val]'(by have := i.isLt; omega)
  let y := row[2*i.val+1]'(by have := i.isLt; omega)
  ⟨2^k, 2*i.val * 2^k, (2*i.val+1) * 2^k, x, y, add x y⟩

/-- Pass the surviving row forward to avoid replaying the early levels
    once for each later stage. Only the depth of the tree is recursive. -/
def fpRows (add : UInt64 → UInt64 → UInt64) (row : Array UInt64)
    (k : Nat) : Nat → List FPAddition
  | 0 => []
  | n+1 => (List.finRange (row.size / 2)).map (fpStagePair add row k) ++
      fpRows add (Butterfly.round add row) (k+1) n

private theorem fpRows_spec (add : UInt64 → UInt64 → UInt64) (xs : Array UInt64)
    (k n : Nat) :
    fpRows add (Butterfly.level add xs k) k n = (List.range' k n).flatMap fun i =>
      let row := Butterfly.level add xs i
      (List.finRange (row.size / 2)).map (fpStagePair add row i) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [fpRows, List.range'_succ, List.flatMap_cons, ← Butterfly.level_succ, ih]

/-- Arithmetic in stage order, then increasing left PID. A lone survivor
    passes through unchanged. It never participates in an extra addition. -/
def fpTree (add : UInt64 → UInt64 → UInt64) (xs : Array UInt64) : List FPAddition :=
  fpRows add xs 0 (Butterfly.height xs.size)

/-- Each listed operation merges two existing subtrees into precisely
    the next row of the same tree whose last row defines the reduction. -/
theorem fpTree_step {add : UInt64 → UInt64 → UInt64} {xs : Array UInt64} {e : FPAddition}
    (mem : e ∈ fpTree add xs) :
    ∃ k i, k < Butterfly.height xs.size ∧ e.stride = 2^k ∧
      e.left = 2*i * 2^k ∧ e.right = (2*i+1) * 2^k ∧
      (Butterfly.level add xs k)[2*i]? = some e.x ∧
      (Butterfly.level add xs k)[2*i+1]? = some e.y ∧
      e.result = add e.x e.y ∧
      (Butterfly.level add xs (k+1))[i]? = some e.result := by
  have spec := fpRows_spec add xs 0 (Butterfly.height xs.size)
  rw [Butterfly.level_zero, ← List.range_eq_range'] at spec
  rw [fpTree, spec] at mem
  obtain ⟨k, hk, he⟩ := List.mem_flatMap.mp mem
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  have hi := i.isLt
  have hx := Array.getElem?_eq_getElem
    (show 2*i.val < (Butterfly.level add xs k).size by omega)
  have hy := Array.getElem?_eq_getElem
    (show 2*i.val+1 < (Butterfly.level add xs k).size by omega)
  refine ⟨k, i.val, List.mem_range.mp hk, rfl, rfl, rfl, hx, hy, rfl, ?_⟩
  rw [Butterfly.level_succ_get, hx, hy]
  rfl

end LLVOS.Protocol.Native
