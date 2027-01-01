module

public import LLVOS.SSA.Check

public section

namespace LLVOS.SSA

private theorem bound {ε α β : Type} {e : Except ε α} {f : α → Except ε β} {x : β}
    (h : (e >>= f) = .ok x) : ∃ y, e = .ok y ∧ f y = .ok x := by
  cases e with
  | error => contradiction
  | ok y => exact ⟨y, rfl, h⟩

variable {g : Graph} {boot : Bool} {idx : Index} {input output : ScalarType}

theorem validated (ok : validate g boot input output = .ok idx) :
    connected g = true ∧ idx.preds = predecessors g ∧
    ∃ defs, infer g (if boot then 3 else 1) input = .ok defs ∧ phisOK g idx defs := by
  unfold validate validateInputs at ok
  obtain ⟨index', hi, rest⟩ := bound ok
  obtain ⟨defs, hd, rest⟩ := bound rest
  dsimp only at rest
  split at rest <;> try contradiction
  rename_i hp
  obtain ⟨_, _, rest⟩ := bound rest
  cases rest
  unfold index at hi
  dsimp only at hi
  split at hi <;> try contradiction
  rename_i hc
  obtain ⟨⟨dom, order⟩, _, hi⟩ := bound hi
  cases hi
  exact ⟨hc, rfl, defs, hd, hp⟩

theorem successor (ok : validate g boot input output = .ok idx) {i j : Nat} {b : Block}
    (src : g[i]? = some b) (edge : j ∈ b.exit.targets) : 0 < j ∧ j < g.size := by
  have hc := (Bool.and_eq_true _ _).mp (validated ok).1
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp src
  simpa using (List.all_eq_true.mp (Array.all_eq_true.mp hc.2 i hi)) j edge

private theorem recorded (es : List (Nat × Nat)) (a : Array (List Nat)) (i j : Nat)
    (hj : j < a.size) :
    i ∈ (es.foldl addPred a)[j]! ↔ i ∈ a[j]! ∨ (i, j) ∈ es := by
  induction es generalizing a with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih _ (by simpa [addPred])]
    rw [getElem!_pos a j hj, getElem!_pos (addPred _ _) j (by simpa [addPred])]
    obtain ⟨s, t⟩ := e
    simp only [addPred, Array.getElem_modify, List.mem_cons, Prod.mk.injEq]
    split <;> grind

theorem predecessor (ok : validate g boot input output = .ok idx) {i j : Nat} {b : Block}
    (src : g[i]? = some b) (edge : j ∈ b.exit.targets) : i ∈ idx.preds[j]! := by
  have hj := (successor ok src edge).2
  rw [(validated ok).2.1, predecessors, recorded _ _ _ _ (by simpa)]
  exact Or.inr (List.mem_flatMap.mpr ⟨(b, i), List.mem_zipIdx_iff_getElem?.mpr
    (by simpa using src), List.mem_map.mpr ⟨j, edge, rfl⟩⟩)

/-- On every real incoming edge, the value selected by the evaluator's
    find? is defined at the end of the predecessor, at the phi's type.
    Duplicate switch destinations have identical incoming values. -/
theorem phi_input (ok : validate g boot input output = .ok idx) {i j : Nat} {b dst : Block}
    (src : g[i]? = some b) (edge : j ∈ b.exit.targets)
    (target : g[j]? = some dst) {p : Phi} (atDst : p ∈ dst.phis) :
    ∃ defs v, infer g (if boot then 3 else 1) input = .ok defs ∧
      (p.inputs.find? (·.1 == i)).map Prod.snd = some v ∧
      available defs idx i (b.body.size + 1) p.ty v = true := by
  obtain ⟨defs, hd, hp⟩ := (validated ok).2.2
  have check := List.all_eq_true.mp hp (dst, j) (List.mem_zipIdx_iff_getElem?.mpr (by simpa))
  obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp atDst
  obtain ⟨bound, rfl⟩ := Array.getElem?_eq_some_iff.mp hk
  have valid := Array.all_eq_true.mp check k bound
  simp only [phiOK, Bool.and_eq_true, beq_iff_eq] at valid
  have present := predecessor ok src edge
  have sorted := (List.mergeSort_perm idx.preds[j]! (fun a b => decide (a ≤ b))).mem_iff.mpr present
  rw [← valid.1.2] at sorted
  obtain ⟨⟨pred, v⟩, hv, rfl⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp sorted)
  obtain ⟨m, hm⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp hv)
  obtain ⟨hm, eq⟩ := Array.getElem?_eq_some_iff.mp hm
  have a := Array.all_eq_true.mp valid.2 m hm
  rw [eq] at a
  simp only [Bool.and_eq_true, beq_iff_eq] at a
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp src
  exact ⟨defs, v, hd, a.2, by simpa [getElem!_pos g pred hi] using a.1⟩

end LLVOS.SSA
