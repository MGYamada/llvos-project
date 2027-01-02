module

public import LLVOS.SSA.Check

public section

namespace LLVOS.SSA

private theorem bound {ε α β : Type} {e : Except ε α} {f : α → Except ε β} {x : β}
    (h : (e >>= f) = .ok x) : ∃ y, e = .ok y ∧ f y = .ok x := by
  cases e with
  | error => contradiction
  | ok y => exact ⟨y, rfl, h⟩

variable {g : Graph} {idx : Index}

theorem indexed (hi : index g = .ok idx) :
    connected g = true ∧ idx.preds = predecessors g := by
  unfold index at hi
  dsimp only at hi
  split at hi <;> try contradiction
  rename_i hc
  obtain ⟨⟨dom, order⟩, _, hi⟩ := bound hi
  cases hi
  exact ⟨hc, rfl⟩

theorem successor (ok : index g = .ok idx) {i j : Nat} {b : Exit}
    (src : g[i]? = some b) (edge : j ∈ b.targets) : 0 < j ∧ j < g.size := by
  have hc := (Bool.and_eq_true _ _).mp (indexed ok).1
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

theorem predecessor (ok : index g = .ok idx) {i j : Nat} {b : Exit}
    (src : g[i]? = some b) (edge : j ∈ b.targets) : i ∈ idx.preds[j]! := by
  have hj := (successor ok src edge).2
  rw [(indexed ok).2, predecessors, recorded _ _ _ _ (by simpa)]
  exact Or.inr (List.mem_flatMap.mpr ⟨(b, i), List.mem_zipIdx_iff_getElem?.mpr
    (by simpa using src), List.mem_map.mpr ⟨j, edge, rfl⟩⟩)

/-- On every real incoming edge, the value selected by the evaluator's
    find? is defined at the end of the predecessor, at the phi's type.
    Duplicate switch destinations have identical incoming values. -/
theorem phi_input (ok : index g = .ok idx) {i j : Nat} {b : Exit}
    (src : g[i]? = some b) (edge : j ∈ b.targets) {p : Phi} {defs : Defs} {endPos : Nat → Nat}
    (preds : matchesPreds idx j (p.inputs.toList.map Prod.fst))
    (valid : phiAvailable defs idx endPos p) :
    ∃ v, (p.inputs.find? (·.1 == i)).map Prod.snd = some v ∧
      available defs idx i (endPos i) p.ty v = true := by
  simp only [matchesPreds, Bool.and_eq_true, beq_iff_eq] at preds
  have present := predecessor ok src edge
  have sorted := (List.mergeSort_perm idx.preds[j]! (fun a b => decide (a ≤ b))).mem_iff.mpr present
  rw [← preds.2] at sorted
  obtain ⟨⟨pred, v⟩, hv, rfl⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp sorted)
  obtain ⟨m, hm⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp hv)
  obtain ⟨hm, eq⟩ := Array.getElem?_eq_some_iff.mp hm
  have a := Array.all_eq_true.mp valid m hm
  rw [eq] at a
  simp only [Bool.and_eq_true, beq_iff_eq] at a
  exact ⟨v, a.2, a.1⟩

end LLVOS.SSA
