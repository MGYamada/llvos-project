module

public import FinSystem.Topology

@[expose] public section

namespace FinSystem

/-- A placement enumerates the source nodes assigned to each target, exactly
    once. Implementations can use a sparse inverse instead of a global scan. -/
structure Placement (S T : FinSystem) extends Hom S T where
  fiber : T.Node → List S.Node
  mem_fiber : ∀ x y, x ∈ fiber y ↔ node x = y
  nodup : ∀ y, (fiber y).Nodup

namespace Placement

variable {S T U : FinSystem}

def id (S : FinSystem) : Placement S S where
  toHom := Hom.id S
  fiber y := [y]
  mem_fiber _ _ := List.mem_singleton
  nodup _ := by simp

def ofHom (f : Hom S T) [DecidableEq T.Node] : Placement S T where
  toHom := f
  fiber y := (S.nodes.list ()).filter (fun x => decide (f.node x = y))
  mem_fiber x y := by simp [S.nodes.complete]
  nodup _ := List.Pairwise.filter _ S.nodes.nodup

/-- Build all inverse fibers in one pass. Prepending in a right fold
    preserves the source enumeration, including empty fibers. -/
def buckets {α : Type} {n : Nat} (rank : α → Fin n) (xs : List α) : Vector (List α) n :=
  xs.foldr (fun x table =>
    let i := rank x
    let prior := table[i.val]
    table.set i.val (x :: prior)) (.replicate n [])

theorem buckets_eq {α : Type} {n : Nat} (rank : α → Fin n) (xs : List α) (r : Fin n) :
    (buckets rank xs)[r.val] = xs.filter (fun x => decide (rank x = r)) := by
  induction xs with
  | nil => simp [buckets]
  | cons x xs ih =>
    unfold buckets at *
    rw [List.foldr_cons, Vector.getElem_set, List.filter_cons]
    by_cases h : rank x = r
    · simp [h, ih]
    · simp [h, show (rank x).val ≠ r.val from fun e => h (Fin.ext e), ih]

def indexed {n : Nat} (S : FinSystem) (rank : S.Node → Fin n) : Placement S (flat n) :=
  let table := buckets rank (S.nodes.list ())
  { toHom := toFlat rank
    fiber := fun r => table[r.val]
    mem_fiber := fun x (r : Fin n) => by
      change x ∈ (buckets rank (S.nodes.list ()))[r.val] ↔ rank x = r
      rw [buckets_eq]
      simp [S.nodes.complete]
    nodup := fun (r : Fin n) => by
      dsimp only [table]
      rw [buckets_eq]
      exact List.Pairwise.filter _ S.nodes.nodup }

theorem nodup_fibers (f : Placement S T) {ys : List T.Node} (h : ys.Nodup) :
    (ys.flatMap f.fiber).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun y _ => f.nodup y, ?_⟩
  apply h.imp
  intro y y' hne x hx x' hx' he
  subst x'
  exact hne (((f.mem_fiber x y).mp hx).symm.trans ((f.mem_fiber x y').mp hx'))

/-- Enumerating fibers in physical order visits each logical node once. -/
theorem partition (f : Placement S T) :
    ((T.nodes.list ()).flatMap f.fiber).Perm (S.nodes.list ()) := by
  apply (List.perm_ext_iff_of_nodup (f.nodup_fibers T.nodes.nodup) S.nodes.nodup).mpr
  intro x
  simp [mem_fiber, S.nodes.complete, T.nodes.complete]

def comp (f : Placement S T) (g : Placement T U) : Placement S U where
  toHom := f.toHom.comp g.toHom
  fiber z := (g.fiber z).flatMap f.fiber
  mem_fiber x z := by simp [mem_fiber, Hom.comp]
  nodup z := f.nodup_fibers (g.nodup z)

def cyclicFiber (m : Nat) {n : Nat} (r : Fin n) : List (Fin m) :=
  (List.range (m / n + 1)).filterMap fun k =>
    if h : r.val + n*k < m then some ⟨r.val + n*k, h⟩ else none

theorem mem_cyclicFiber {m n : Nat} (i : Fin m) (r : Fin n) :
    i ∈ cyclicFiber m r ↔ i.val % n = r.val := by
  simp only [cyclicFiber, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨k, _, h⟩
    split at h
    · cases h
      exact (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt r.isLt)
    · contradiction
  · intro hi
    refine ⟨i.val/n, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt i.isLt)), ?_⟩
    have he : r.val + n * (i.val/n) = i.val := by rw [← hi, Nat.mod_add_div]
    have hl : r.val + n * (i.val/n) < m := by rw [he]; exact i.isLt
    rw [dite_eq_left hl]
    exact congrArg some (Fin.ext he)

/-- At most one more candidate than local nodes. The full graph is never built. -/
def roundRobin (m n : Nat) (hn : 0 < n) : Placement (ring m) (flat n) where
  toHom := FinSystem.roundRobin m n hn
  fiber := cyclicFiber m
  mem_fiber i r := (mem_cyclicFiber i r).trans ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  nodup r := by
    apply List.Pairwise.filterMap _ _ List.nodup_range
    intro k l h i hi j hj he
    subst j
    split at hi <;> split at hj <;> try contradiction
    exact h (Nat.mul_left_cancel hn (Nat.add_left_cancel
      (congrArg Fin.val (Option.some.inj (hi.trans hj.symm)))))

end Placement
end FinSystem
