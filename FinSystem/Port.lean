module

public import FinSystem.Protocol

@[expose] public section

/-! A directed port selects a partial matching of the quiver. A boundary
    has no edge. A periodic port can have a loop or a parallel edge. -/

namespace FinSystem

structure Port (S : FinSystem) where
  target : S.Node → Option S.Node
  source : S.Node → Option S.Node
  matched : ∀ x y, target x = some y ↔ source y = some x
  edge : ∀ x y, target x = some y → { e : S.Edge // S.src e = x ∧ S.dst e = y }

variable {S T : FinSystem}

def Exchange.port (e : Exchange S) : Port S where
  target x := some (e.target x)
  source y := some (e.source y)
  matched x y := by simp [e.matched]
  edge x _ h := ⟨e.edge x, e.origin x, Option.some.inj h⟩

namespace Port

def axisPort (n : Nat) (periodic : Bool) (s : Side) : Port (axis n periodic) :=
  let enabled := fun i : Fin n => periodic = true ∨
    (if s = .prev then 0 < i.val else i.val + 1 < n)
  let _ : DecidablePred enabled := fun _ => by unfold enabled; infer_instance
  { target := fun i => if enabled i then some (neighbor i s) else none
    source := fun j =>
      let i := neighbor j s.opposite
      if enabled i then some i else none
    matched := by
      intro (i : Fin n) (j : Fin n)
      constructor
      · split
        · intro h
          dsimp only
          rw [← Option.some.inj h, neighbor_inverse]
          exact ite_eq_left (by assumption)
        · simp
      · dsimp only
        split
        · intro h
          rw [← Option.some.inj h, ite_eq_left (by assumption)]
          simp [show neighbor (neighbor j s.opposite) s = j from by
            simpa using neighbor_inverse j s.opposite]
        · simp
    edge := by
      intro (i : Fin n) (j : Fin n) h
      split at h
      · rename_i ok
        exact ⟨⟨(i, s), ok⟩, rfl, Option.some.inj h⟩
      · contradiction }

def left (p : Port S) (T : FinSystem) : Port (box S T) where
  target x := (p.target x.1).map (·, x.2)
  source y := (p.source y.1).map (·, y.2)
  matched := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    change (p.target a).map (·, b) = some (c, d) ↔ (p.source c).map (·, d) = some (a, b)
    simp [Option.map_eq_some_iff, p.matched, eq_comm (a := d), ← and_assoc]
  edge := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change (p.target a).map (·, b) = some (c, d) at h
    have z : p.target a = some c ∧ b = d := by
      obtain ⟨_, he, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      exact ⟨he, rfl⟩
    let e := p.edge a c z.1
    exact ⟨.inl (e.val, b), Prod.ext e.property.1 rfl, Prod.ext e.property.2 z.2⟩

def right (S : FinSystem) (p : Port T) : Port (box S T) where
  target x := (p.target x.2).map (x.1, ·)
  source y := (p.source y.2).map (y.1, ·)
  matched := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    change (p.target b).map (a, ·) = some (c, d) ↔ (p.source d).map (c, ·) = some (a, b)
    simp [Option.map_eq_some_iff, p.matched, eq_comm (a := c)]
  edge := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change (p.target b).map (a, ·) = some (c, d) at h
    have z : p.target b = some d ∧ a = c := by
      obtain ⟨_, he, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      exact ⟨he, rfl⟩
    let e := p.edge b d z.1
    exact ⟨.inr (a, e.val), Prod.ext rfl e.property.1, Prod.ext z.2 e.property.2⟩

theorem nodup_sources (p : Port S) {ys : List S.Node} (h : ys.Nodup) :
    (ys.filterMap p.source).Nodup := by
  apply List.Pairwise.filterMap p.source _ h
  intro y z ne x hy w hz eq
  subst w
  exact ne (Option.some.inj (((p.matched x y).mpr hy).symm.trans ((p.matched x z).mpr hz)))

theorem sources (p : Port S) :
    ((S.nodes.list ()).filterMap p.source).Perm
      ((S.nodes.list ()).filter fun x => (p.target x).isSome) := by
  apply (List.perm_ext_iff_of_nodup (p.nodup_sources S.nodes.nodup)
    (List.Pairwise.filter _ S.nodes.nodup)).mpr
  intro x
  simp [List.mem_filterMap, S.nodes.complete, Option.isSome_iff_exists, p.matched]

private theorem pad {α β : Type} (f : α → Option α) (xs : List α) (z : β) (v : α → β) :
    (xs.map fun x => (f x).elim z v).Perm
      ((xs.filterMap f).map v ++ List.replicate (xs.length - (xs.filterMap f).length) z) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : f x with
    | some y => simpa [hx] using ih.cons (v y)
    | none =>
      have le := List.length_filterMap_le f xs
      have len : xs.length + 1 - (xs.filterMap f).length =
          xs.length - (xs.filterMap f).length + 1 := by omega
      simpa [hx, len, List.replicate_succ] using List.perm_cons_append_cons z ih

/-- A shift retains exactly the values of nodes with outgoing edges.
    Fill the remaining slots with the boundary value. -/
theorem filled {α : Type} (p : Port S) (z : α) (v : S.Node → α) :
    ((S.nodes.list ()).map fun y => (p.source y).elim z v).Perm
      ((S.nodes.list ()).map fun x => if (p.target x).isSome then v x else z) := by
  let keep := fun x => (p.target x).isSome
  have a := pad p.source (S.nodes.list ()) z v
  have b := pad (Option.guard keep) (S.nodes.list ()) z v
  rw [List.filterMap_eq_filter] at b
  rw [p.sources.length_eq] at a
  have eq : (fun x => (Option.guard keep x).elim z v) =
      fun x => if (p.target x).isSome then v x else z := by
    funext x
    unfold Option.guard keep
    split <;> rfl
  rw [eq] at b
  exact a.trans (((p.sources.map v).append_right _).trans b.symm)

def sends [DecidableEq T.Node] (p : Port S) (φ : Placement S T) (a b : T.Node) :=
  (φ.fiber a).filter fun x => decide ((p.target x).map φ.node = some b)

def receives [DecidableEq T.Node] (p : Port S) (φ : Placement S T) (a b : T.Node) :=
  ((φ.fiber b).filterMap p.source).filter fun x => decide (φ.node x = a)

theorem peer_perm [DecidableEq T.Node] (p : Port S) (φ : Placement S T) (a b : T.Node) :
    (p.sends φ a b).Perm (p.receives φ a b) := by
  apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (φ.nodup a))
    (List.Pairwise.filter _ (p.nodup_sources (φ.nodup b)))).mpr
  intro x
  simp only [List.mem_filter, List.mem_filterMap, φ.mem_fiber, decide_eq_true_eq,
    Option.map_eq_some_iff, p.matched]
  exact ⟨fun ⟨ha, y, he, hb⟩ => ⟨⟨y, hb, he⟩, ha⟩, fun ⟨⟨y, hb, he⟩, ha⟩ => ⟨ha, y, he, hb⟩⟩

theorem peer_fifo [DecidableEq T.Node] (p : Port S) (φ : Placement S T)
    (pid : S.Node → Nat) (a b : T.Node) :
    ((p.sends φ a b).map pid).mergeSort = ((p.receives φ a b).map pid).mergeSort := by
  let left := (p.sends φ a b).map pid
  let right := (p.receives φ a b).map pid
  have sorted (xs : List Nat) : List.Pairwise (· ≤ ·) xs.mergeSort := by
    simpa using List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
      (by simp; omega) (by simp; omega) xs
  have perm : left.Perm right := (p.peer_perm φ a b).map pid
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
    (sorted left) (sorted right)
    ((List.mergeSort_perm left _).trans (perm.trans (List.mergeSort_perm right _).symm))

end Port
end FinSystem
