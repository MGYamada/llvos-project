module

public import LLVOS.Ownership.Effect

@[expose] public section

/-! Independent numeric validation. A slot is a physical entry of the
    verifier's site array. Distinct tickets are compared even when their
    slices and modes are identical. -/

namespace LLVOS.Ownership.Numeric
open Check

def allocation : Slot → Option (Nat × Bool)
  | .region total shared => some (total, shared)
  | _ => none

def regions (env : Env) : Heap := fun r => env.slots[r]?.bind allocation

def HeldAt (env : Env) (id : Nat) (l : Loan) : Prop :=
  env.slots[id]?.bind Slot.loan = some l

structure Admits (env : Env) (l : Loan) : Prop where
  bounded : Bounded (regions env) l.view
  compatible : ∀ {k x}, HeldAt env k x → l.compatible x = true

structure Sound (env : Env) (m : Heap) : Prop where
  regions_eq : regions env = m
  valid : ∀ {i x}, HeldAt env i x → Bounded m x.view
  compatible : ∀ {i j x y}, HeldAt env i x → HeldAt env j y → i ≠ j → x.compatible y = true

variable {env env' : Env} {m : Heap} {i j : Nat} {a b : Slot}
  {v : Slice} {mode : Right} {l : Loan}

theorem initial : Sound {} empty := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    simp [regions, empty]
  · simp [HeldAt]
  · simp [HeldAt]

theorem reserve_ok (ok : reserve env v mode = .ok ()) : Admits env ⟨v, mode⟩ := by
  unfold reserve at ok
  split at ok <;> try contradiction
  next total shared live =>
    dsimp only at ok
    split at ok <;> try contradiction
    next bounds =>
      split at ok <;> try contradiction
      next free =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at bounds
        constructor
        · exact ⟨by simp [regions, live, allocation, bounds.1.1.1, bounds.1.1.2],
            bounds.1.2, Nat.le_trans bounds.2 (Nat.le_of_eq bounds.1.1.1.symm)⟩
        · intro k x hx
          exact (Env.compatible_iff _ _).mp free hx

theorem Sound.frame (h : Sound env m) (eq : regions env' = regions env)
    (less : ∀ {j x}, HeldAt env' j x → HeldAt env j x) : Sound env' m :=
  ⟨eq.trans h.regions_eq, fun hx => h.valid (less hx),
    fun hx hy => h.compatible (less hx) (less hy)⟩

theorem Sound.replace (h : Sound env m) (atI : env.slots[i]? = some a)
    (same : allocation b = allocation a) (less : ∀ x, b.loan = some x → a.loan = some x) :
    Sound (env.set! i b) m := by
  obtain ⟨hi, hv⟩ := Array.getElem?_eq_some_iff.mp atI
  apply h.frame
  · funext j
    by_cases eq : i = j
    · subst j
      simp [regions, Env.set!, Array.set!_eq_setIfInBounds, hi, hv, same]
    · simp [regions, Env.set!, Array.set!_eq_setIfInBounds, eq]
  · intro j x
    by_cases eq : i = j
    · subst j
      simpa [HeldAt, Env.set!, Array.set!_eq_setIfInBounds, hi, hv] using less x
    · simp [HeldAt, Env.set!, Array.set!_eq_setIfInBounds, eq]

theorem Sound.push (h : Sound env m) (no : allocation b = none)
    (issued : ∀ l, b.loan = some l → Admits env l) : Sound (env.push b) m := by
  have loans {i x} (p : HeldAt (env.push b) i x) :
      (i = env.slots.size ∧ Admits env x) ∨ HeldAt env i x := by
    unfold HeldAt at p
    rw [Env.push, Array.getElem?_push] at p
    split at p
    next eq => exact .inl ⟨eq, issued _ p⟩
    · exact .inr p
  refine ⟨?_, ?_, ?_⟩
  · rw [← h.regions_eq]
    funext j
    simp only [regions, Env.push, Array.getElem?_push]
    split
    next eq => subst j; simp [no]
    · rfl
  · intro i x hx
    rcases loans hx with ⟨_, grant⟩ | old
    · rw [← h.regions_eq]; exact grant.bounded
    · exact h.valid old
  · intro i j x y hx hy ne
    rcases loans hx with ⟨eq, grant⟩ | old <;> rcases loans hy with ⟨eq', grant'⟩ | old'
    · exact (ne (eq.trans eq'.symm)).elim
    · exact grant.compatible old'
    · rw [compatible_comm]; exact grant'.compatible old
    · exact h.compatible old old' ne

theorem fresh_ok (ok : fresh env i a = .ok env') : i = env.slots.size ∧ env' = env.push a := by
  unfold fresh at ok
  split at ok <;> try contradiction
  next same => cases ok; exact ⟨beq_iff_eq.mp same, rfl⟩

theorem Sound.passive (h : Sound env m) (ok : fresh env i a = .ok env')
    (no : allocation a = none) (plain : a.loan = none) : Sound env' m := by
  obtain ⟨_, rfl⟩ := fresh_ok ok
  exact h.push no (by simp [plain])

theorem Sound.alloc (h : Sound env m) (ok : fresh env v.region (.region v.total v.shared) = .ok env') :
    Sound env' (update m (.memory (.alloc v))) := by
  obtain ⟨size, rfl⟩ := fresh_ok ok
  have prior {i x} (p : HeldAt (env.push (.region v.total v.shared)) i x) :
      HeldAt env i x := by
    unfold HeldAt at p
    rw [Env.push, Array.getElem?_push] at p
    split at p
    · contradiction
    · exact p
  refine ⟨?_, ?_, fun hx hy => h.compatible (prior hx) (prior hy)⟩
  · rw [← h.regions_eq]
    funext j
    simp only [regions, Env.push, Array.getElem?_push, update, size]
    split <;> rfl
  · intro i x hx
    obtain ⟨live, pos, stop⟩ := h.valid (prior hx)
    have ne : x.view.region ≠ v.region := by
      intro eq
      rw [← h.regions_eq, eq, size] at live
      simp [regions] at live
    exact ⟨by simpa [update, ne] using live, pos, stop⟩

theorem Sound.free (h : Sound env m) {n shared} (old : env.slots[i]? = some (.region n shared))
    (ok : reserve env ⟨i, n, 0, n, shared, none⟩ .write = .ok ()) :
    Sound (env.set! i .consumed) (update m (.memory (.free i))) := by
  have prior {j x} (p : HeldAt (env.set! i .consumed) j x) : HeldAt env j x := by
    simp only [HeldAt, Env.set!, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at p
    split at p
    · split at p <;> contradiction
    · exact p
  refine ⟨?_, ?_, fun hx hy => h.compatible (prior hx) (prior hy)⟩
  · rw [← h.regions_eq]
    funext j
    by_cases ne : i = j
    · subst j
      simp only [regions, Env.set!, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, update,
        ↓reduceIte]
      split <;> rfl
    · simp [regions, Env.set!, Array.set!_eq_setIfInBounds, update, ne, Ne.symm ne]
  · intro j x hx
    obtain ⟨live, pos, stop⟩ := h.valid (prior hx)
    have ne : x.view.region ≠ i := by
      intro eq
      rw [← h.regions_eq, eq] at live
      simp [regions, old, allocation] at live
      have disjoint := (reserve_ok ok).compatible (prior hx)
      have overlap := Loan.task_blocks_window ⟨i, n, 0, n, shared, none⟩ x eq.symm
        (by simp only [Slice.stop]; omega) (by simp only [Slice.stop] at *; omega)
      exact Bool.noConfusion (disjoint.symm.trans overlap)
    exact ⟨by simpa [update, ne] using live, pos, stop⟩

open Tickets (sites ofSlot put)

theorem sites_set (old : env.slots[i]? = some a) (b : Slot) :
    sites (env.set! i b) = put (sites env) i (ofSlot b) := by
  obtain ⟨bound, _⟩ := Array.getElem?_eq_some_iff.mp old
  funext j
  by_cases eq : i = j
  · subst j; simp [sites, put, Env.set!, Array.set!_eq_setIfInBounds, bound]
  · simp [sites, put, Env.set!, Array.set!_eq_setIfInBounds, eq, Ne.symm eq]

theorem sites_same (old : env.slots[i]? = some a) (same : ofSlot b = ofSlot a) :
    sites (env.set! i b) = sites env := by
  rw [sites_set old, same]
  funext j
  by_cases eq : j = i <;> simp [put, eq, sites, old]

theorem sites_fresh (ok : fresh env i a = .ok env') :
    sites env i = none ∧ sites env' = put (sites env) i (ofSlot a) := by
  obtain ⟨rfl, rfl⟩ := fresh_ok ok
  refine ⟨by simp [sites], ?_⟩
  funext j
  simp only [sites, put, Env.push, Array.getElem?_push]
  split <;> rfl

theorem sites_passive (ok : fresh env i a = .ok env') (plain : ofSlot a = none) :
    sites env' = sites env := by
  obtain ⟨unused, eq⟩ := sites_fresh ok
  rw [eq, plain]
  funext j
  by_cases e : j = i <;> simp [put, e, unused]

def settled (g : Nat) (s : Slot) : Slot := match s with
  | .returned w => if w.right.group? == some g then .consumed else s
  | _ => s

private theorem lookup_commit (e : Env) (g i k : Nat) :
    (e.commit g i).slots[k]? =
      if k = i then e.slots[k]?.map (settled g) else e.slots[k]? := by
  unfold Env.commit
  by_cases same : k = i
  · subst k
    cases h : e.slots[i]? with
    | none => simp [h]
    | some s =>
      cases s <;> simp [settled, h]
      obtain ⟨bound, found⟩ := Array.getElem?_eq_some_iff.mp h
      split <;> simp [Env.set!, Array.set!_eq_setIfInBounds, bound, found]
  · split <;> simp [same]
    split <;> simp [Env.set!, Array.set!_eq_setIfInBounds, Ne.symm same]

private theorem lookup_commits (e : Env) (g k : Nat) (xs : List Nat) :
    (xs.foldl (fun t i => t.commit g i) e).slots[k]? =
      if k ∈ xs then e.slots[k]?.map (settled g) else e.slots[k]? := by
  induction xs generalizing e with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldl_cons, ih, lookup_commit]
    by_cases eq : k = i
    · simp [eq]
      intro _
      cases e.slots[i]? with
      | none => rfl
      | some s =>
        cases s <;> try rfl
        case returned w =>
          by_cases h : w.right.group? = some g <;> simp [settled, h]
    · simp [eq]

theorem lookup_settle (e : Env) (g k : Nat) :
    (e.settle g).slots[k]? = e.slots[k]?.map (settled g) := by
  simp only [Env.settle, lookup_commits]
  split
  · rfl
  next missing =>
    cases l : e.slots[k]? with
    | none => rfl
    | some s =>
      cases s <;> try rfl
      exact (missing (e.covers l rfl)).elim

theorem sites_settle (env : Env) (g : Nat) :
    sites (env.settle g) = Tickets.settle (sites env) g := by
  funext i
  simp only [sites, lookup_settle, Tickets.settle]
  cases env.slots[i]? with
  | none => rfl
  | some s =>
    cases s <;> try rfl
    case returned w =>
      by_cases e : w.right.group? = some g <;>
        simp [e, settled, ofSlot, Option.filter, Tickets.keep]

end LLVOS.Ownership.Numeric
