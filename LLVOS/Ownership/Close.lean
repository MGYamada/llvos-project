module

public import LLVOS.Ownership.Action

public section

namespace LLVOS.Ownership
open Verify Tickets

variable {c t : Context} {m : Heap} {a : String} {g : Nat} {op : Op}

private theorem lookup_commit (e : Environment) (g : Nat) (a k : String) :
    (e.commit g a).lookup k =
      if k = a then (e.lookup k).map (Binding.settle g) else e.lookup k := by
  unfold Environment.commit
  by_cases h : k = a
  · subst k
    cases h : e.lookup a with
    | none => simp [h]
    | some b =>
      cases b <;> simp [Binding.settle, h]
      split <;> simp [Environment.lookup_set, *]
  · split <;> simp [h]
    split <;> simp [Environment.lookup_set, h]

private theorem lookup_commits (e : Environment) (g : Nat) (k : String) (xs : List String) :
    (xs.foldl (fun e a => e.commit g a) e).lookup k =
      if k ∈ xs then (e.lookup k).map (Binding.settle g) else e.lookup k := by
  induction xs generalizing e with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih, lookup_commit]
    by_cases eq : k = a
    · simp [eq]
      intro _
      cases e.lookup a with
      | none => rfl
      | some b =>
        cases b <;> try rfl
        case returned i w =>
          by_cases h : w.right.group? = some g <;> simp [Binding.settle, h]
    · simp [eq]

theorem lookup_settle (c : Context) (g : Nat) (k : String) :
    (c.settle g).env.lookup k = (c.env.lookup k).map (Binding.settle g) := by
  simp only [Context.settle, lookup_commits]
  split
  · rfl
  next missing =>
    cases l : c.env.lookup k with
    | none => rfl
    | some b =>
      cases b <;> try rfl
      exact (missing (Environment.active_of_loan l rfl)).elim

theorem names_settle (c : Context) (g : Nat) :
    names (c.settle g) = fun a => (names c a).filter (fun p => keep g p.2) := by
  funext k
  unfold names
  rw [lookup_settle]
  cases c.env.lookup k with
  | none => rfl
  | some b =>
    cases b <;> try rfl
    case pending _ token _ => cases token <;> rfl
    case returned i win =>
      by_cases e : win.right.group? = some g <;>
        simp [Binding.settle, keep, ofBinding, Option.filter, e]

theorem Safe.settle (h : Safe c m) (group : Nat) : Safe (c.settle group) m := by
  apply h.frame (t := c.settle group) (Nat.le_refl _)
  · exact (c.settle group).env.distinct
  · intro k v
    unfold Owner
    rw [lookup_settle]
    cases c.env.lookup k with
    | none => simp
    | some b =>
      cases b <;> simp [Binding.settle]
      split <;> simp
  · intro k l
    unfold Held
    rw [lookup_settle]
    cases c.env.lookup k with
    | none => simp
    | some b =>
      cases b <;> simp [Binding.settle]
      split <;> simp [Binding.loan]

private theorem last_of_any {w : World}
    (no : ¬ (({ c with world := w } : Context).set a .consumed).env.loans.any (openInGroup g) = true) :
    Last c a g := by
  intro k id win ne old group
  apply no
  apply List.any_eq_true.mpr
  refine ⟨(k, .window id win), lookup_mem ?_ rfl, by simp [openInGroup, group]⟩
  rw [lookup_set, ite_eq_right ne]
  exact old

/-- Check the lifetime of every protected name, including returned loans
    of other epochs on unrelated allocations. -/
theorem close_preserves (ok : c.close a = .ok (t, op)) : Preserves c t (some op) := by
  unfold Context.close at ok
  split at ok <;> try contradiction
  next id w old =>
    obtain ⟨u, evt, ok⟩ := bind_ok.mp ok
    obtain ⟨world, rfl⟩ := event_ok evt
    have ticket : names c a = some (id, .window w) := by simp [names, old, ofBinding]
    let base := { c with world := world }
    let mid := base.set a .consumed
    have prior {k b} (p : c.env.lookup k = some b) (ne : k ≠ a) :
        mid.env.lookup k = some b := by
      unfold mid
      rw [lookup_set, ite_eq_right ne]
      exact p
    have baseSafe {m} (h : Safe c m) : Safe base m := h.clock rfl (Nat.le_refl _)
    have midSafe {m} (h : Safe c m) : Safe mid m :=
      (baseSafe h).drop (a := a) (by simp [Owner, base, old]) (by simp) rfl
    split at ok
    next group hg =>
      dsimp only at ok
      split at ok
      next active =>
        cases ok
        refine ⟨Nat.le_refl _, ?_, trivial, ?_, ?_⟩
        · intro k b hb _
          by_cases eq : k = a
          · subst k
            have e := Option.some.inj (hb.symm.trans old)
            subst b
            exact .inr ⟨.returned id w, by simp [lookup_set], .defer hg⟩
          · exact .inl (by rw [lookup_set, ite_eq_right eq]; exact prior hb eq)
        · intro m h
          apply (baseSafe h).frame (t := mid.set a (.returned id w)) (Nat.le_refl _)
            ((midSafe h).distinct.set _ _)
          · intro k v
            by_cases ne : k = a
            · simp [Owner, lookup_set, ne, base, old]
            · simp [Owner, mid, lookup_set, ne]
          · intro k l
            by_cases ne : k = a
            · simp [Held, lookup_set, ne, base, old, Binding.loan]
            · simp [Held, mid, lookup_set, ne]
        · intro s t h step
          have eq : names (mid.set a (.returned id w)) =
              put (names c) a (some (id, .returned w)) := by
            unfold mid
            rw [names_set, names_set]
            funext b
            by_cases e : b = a <;> simp [put, e, ofBinding, base, names]
          rw [eq, h.close ticket step]
          exact h.replace ticket (h.site ticket) (some (.returned w))
      next no =>
        cases ok
        have last : Last c a group := last_of_any (w := world) no
        refine ⟨Nat.le_refl _, ?_, trivial, fun h => (midSafe h).settle group, ?tracks⟩
        case tracks =>
          intro s t h step
          rw [names_settle, names_set, h.close ticket step, hg]
          exact (h.clear ticket).settle group
        intro k b hb _
        rw [lookup_settle]
        by_cases eq : k = a
        · subst k
          have e := Option.some.inj (hb.symm.trans old)
          subst b
          exact .inr ⟨.consumed, by simp [lookup_set, Binding.settle], .last hg last⟩
        · rw [prior hb eq]
          cases b with
          | returned handle other =>
            by_cases matchGroup : other.right.group? = some group
            · exact .inr ⟨.consumed, by simp [Binding.settle, matchGroup],
                .commit matchGroup old hg last⟩
            · exact .inl (by simp [Binding.settle, matchGroup])
          | _ => exact .inl rfl
    next ordinary =>
      cases ok
      have no : w.right.group? = none := by
        cases h : w.right.group? with
        | none => rfl
        | some g => exact (ordinary g h).elim
      refine ⟨Nat.le_refl _, ?_, trivial, fun h => midSafe h, ?tracks⟩
      case tracks =>
        intro s t h step
        rw [names_set, h.close ticket step, no]
        exact h.clear ticket
      intro k b hb _
      by_cases eq : k = a
      · subst k
        have e := Option.some.inj (hb.symm.trans old)
        subst b
        exact .inr ⟨.consumed, by simp [lookup_set], .close no⟩
      · exact .inl (prior hb eq)

end LLVOS.Ownership
