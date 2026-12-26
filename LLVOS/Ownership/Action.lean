module

public import LLVOS.Ownership.Effect

public section

namespace LLVOS.Ownership
open Verify Tickets

variable {c t : Context} {k : String} {id : Nat} {d : Target} {ac : Access}
  {v : Slice} {b : Binding} {op : Op}

theorem fresh_ok (ok : c.fresh k = .ok ()) : c.env.lookup k = none := by
  unfold Context.fresh at ok
  obtain ⟨_, _, ok⟩ := bind_ok.mp ok
  split at ok
  · contradiction
  next free =>
    cases h : c.env.lookup k with
    | none => rfl
    | some => simp [h] at free

theorem view_ok (ok : c.view k = .ok v) : Owner c k v := by
  unfold Context.view at ok
  split at ok
  next h => cases ok; exact h
  · contradiction

theorem event_ok {e : Event} (ok : c.event e = .ok t) : ∃ w, t = { c with world := w } := by
  unfold Context.event at ok
  split at ok
  · cases ok; exact ⟨_, rfl⟩
  · contradiction

theorem define_ok (ok : c.define k b = .ok t) :
    c.env.lookup k = none ∧ t = { c.set k b with next := c.next + 1 } := by
  obtain ⟨_, hf, hd⟩ := bind_ok.mp ok
  cases hd
  exact ⟨fresh_ok hf, rfl⟩

theorem issue_ok {token : Completion} (ok : c.issue k token = .ok t) :
    c.env.lookup k = none ∧ ∃ w, t = { c.set k (.pending c.next token .writer) with
                                    world := w, next := c.next + 1 } := by
  unfold Context.issue at ok
  obtain ⟨_, hf, rest⟩ := bind_ok.mp ok
  obtain ⟨u, hv, hd⟩ := bind_ok.mp rest
  obtain ⟨w, rfl⟩ := event_ok hv
  cases hd
  exact ⟨fresh_ok hf, w, rfl⟩

theorem Frame.access {act : Action} (ok : c.access k act = .ok t) : Frame c t := by
  unfold Context.access at ok
  obtain ⟨⟨id, d, ac⟩, field, ok⟩ := bind_ok.mp ok
  have prior : c.env.lookup k = some (.field id d ac) ∧ ac ≠ .released := by
    unfold Context.field at field
    split at field <;> try contradiction
    next name i a x h =>
      cases field
      exact ⟨h, by rintro rfl; contradiction⟩
  dsimp only at ok
  split at ok <;> try contradiction
  cases ok
  refine ⟨Nat.le_refl _, ?_, fun h => h.drop ?_ (by simp) rfl,
    names_passive (by simp [names, prior.1, ofBinding]) rfl⟩
  · intro a b old prot
    rw [lookup_set]
    split
    next eq =>
      subst a
      have e := Option.some.inj (old.symm.trans prior.1)
      subst b
      cases ac <;> simp_all [Protected]
    · exact old
  · simp [Owner, prior.1]

theorem Frame.field (ok : c.define k (.field id d ac) = .ok t) : Frame c t := by
  obtain ⟨unused, rfl⟩ := define_ok ok
  exact (Frame.passive (val := .field id d ac) unused (by simp) rfl).trans
    (Frame.clock rfl (Nat.le_succ _))

theorem Frame.issue {token : Completion} (passive : ∀ v, token ≠ .task v)
    (ok : c.issue k token = .ok t) : Frame c t := by
  obtain ⟨unused, w, rfl⟩ := issue_ok ok
  refine (Frame.passive (val := .pending c.next token .writer) unused (by simp) ?_).trans
    (Frame.clock rfl (Nat.le_succ _))
  cases token <;> simp_all [Binding.loan]

theorem publish_ok {dest : Option String} (ok : c.publish id d ac dest = .ok (t, op)) :
    Frame c t ∧ op = .wait id d (dest.map fun _ => id) := by
  cases dest with
  | none => cases ok; exact ⟨Frame.refl _, rfl⟩
  | some name =>
    simp only [Context.publish, bind_ok, pure_ok, Prod.mk.injEq] at ok
    obtain ⟨_, hf, rfl, rfl⟩ := ok
    exact ⟨Frame.passive (fresh_ok hf) (by simp) rfl, rfl⟩

theorem wait_preserves {dest : Option String} (ok : c.wait k dest = .ok (t, op)) :
    Preserves c t (some op) := by
  unfold Context.wait at ok
  split at ok <;> try contradiction
  next id token dst old =>
    split at ok <;> try contradiction
    next ready _ =>
      obtain ⟨u, event, ok⟩ := bind_ok.mp ok
      obtain ⟨w, rfl⟩ := event_ok event
      let c' := { c with world := w }
      have start : Frame c c' := Frame.clock rfl (Nat.le_refl _)
      have cleared (passive : ∀ v, token ≠ .task v) : Frame c (c'.set k .consumed) :=
        start.trans (Frame.consume (a := k) (b := .pending id token dst) old (by simp)
          (by cases token <;> simp_all [Protected]))
      cases token with
      | task v =>
        cases dest <;> try contradiction
        cases ok
        refine ⟨Nat.le_refl _, ?_, trivial, ?_, ?_⟩
        · intro a b found _
          rw [lookup_set]
          by_cases same : a = k
          · subst a
            have e := Option.some.inj (found.symm.trans old)
            subst b
            exact .inr ⟨.consumed, by simp, .await⟩
          · exact .inl (by rw [ite_eq_right same]; exact found)
        · intro m h
          exact (start.safe h).drop (a := k) (by simp [Owner, c', old]) (by simp) rfl
        · intro s t h change
          have prev : names c k = some (id, .task v) := by simp [names, old, ofBinding]
          rw [names_set, show t = put s id none from change]
          exact h.clear prev
      | group d =>
        obtain ⟨ending, rfl⟩ := publish_ok (c := c'.set k .consumed)
          (id := id) (d := d) (ac := ready) (dest := dest) ok
        exact ((cleared (by simp)).trans ending).preserves trivial (fun _ => rfl) (fun _ _ e => e)
      | request src =>
        obtain ⟨r, read, ok⟩ := bind_ok.mp ok
        have done_ := (cleared (by simp)).trans (Frame.access (act := .endRead) (k := src) read)
        obtain ⟨ending, rfl⟩ := publish_ok (c := r) (id := id) (d := .all)
          (ac := ready) (dest := dest) ok
        exact (done_.trans ending).preserves trivial (fun _ => rfl) (fun _ _ e => e)

end LLVOS.Ownership
