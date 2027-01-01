module

public import LLVOS.Ownership.Partition
public import LLVOS.Ownership.Close

public section

namespace LLVOS.Ownership
open Verify Tickets

variable {c t : Context} {m : Heap} {op : Option Op} {layout : Layout}

private theorem put_empty (h : names c k = none) :
    put (names c) k none = names c := by
  funext j
  by_cases e : j = k <;> simp [put, e, h]

private theorem empty_owner {a : String} {v : Slice} (h : Owner c a v) : names c a = none :=
  by simp [names, show c.env.lookup a = _ from h, ofBinding]

private theorem empty_unused {a : String} (h : c.env.lookup a = none) : names c a = none :=
  by simp [names, h]

/-- Every branch of the executable source transition has a preservation
    proof. No hypotheses on the parser or on the remainder of the input. -/
theorem execute_preserves {instr : Instruction}
    (ok : execute layout c instr = .ok (t, op)) : Preserves c t op := by
  cases instr with
  | split a b src k =>
    simp only [execute, bind_ok] at ok
    obtain ⟨v, hv, _, avail, n, _, ok⟩ := ok
    split at ok <;> try contradiction
    next cut =>
      simp only [bind_ok] at ok
      obtain ⟨_, fa, _, fb, ok⟩ := ok
      split at ok <;> try contradiction
      next ne =>
        cases ok
        have own := view_ok hv
        have left := fresh_ok fa
        have right := fresh_ok fb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at cut
        simp only [beq_iff_eq] at ne
        refine ⟨Nat.le_refl _, ?_, trivial, fun h => h.split own avail cut left right ne,
          Tracks.idle (op := none) ?tickets (fun _ _ e => e)⟩
        case tickets =>
          simp only [names_set, ofBinding, put_empty (empty_owner own), put_empty (empty_unused left),
            put_empty (empty_unused right)]
        intro name old found locked
        exact .inl (by simp only [lookup_set, ite_eq_right (unused_ne right found),
          ite_eq_right (unused_ne left found), ite_eq_right (owner_ne own found locked), found])
  | merge dst a b =>
    simp only [execute, bind_ok] at ok
    obtain ⟨x, hx, y, hy, ok⟩ := ok
    split at ok <;> try contradiction
    next adj =>
      simp only [bind_ok, pure_ok, Prod.mk.injEq] at ok
      obtain ⟨_, avail, _, fresh, rfl, rfl⟩ := ok
      simp only [Bool.and_eq_true, beq_iff_eq] at adj
      have left := view_ok hx
      have right := view_ok hy
      have unused := fresh_ok fresh
      refine ⟨Nat.le_refl _, ?_, trivial, fun h => h.merge left right adj.1 adj.2 avail unused,
        Tracks.idle (op := none) ?tickets (fun _ _ e => e)⟩
      case tickets =>
        simp only [names_set, ofBinding, put_empty (empty_owner left), put_empty (empty_owner right),
          put_empty (empty_unused (c := c) unused)]
      intro name old found locked
      exact .inl (by simp only [lookup_set, ite_eq_right (unused_ne unused found),
        ite_eq_right (owner_ne right found locked), ite_eq_right (owner_ne left found locked), found])
  | alloc dst n shared element =>
    rw [execute] at ok
    split at ok <;> try contradiction
    next nonzero =>
      simp only [bind_ok, pure_ok, Prod.mk.injEq] at ok
      obtain ⟨_, defn, rfl, rfl⟩ := ok
      obtain ⟨unused, rfl⟩ := define_ok defn
      have pos : 0 < n := Nat.pos_of_ne_zero (by simpa using nonzero)
      refine ⟨Nat.le_succ _, ?_, ⟨rfl, rfl, dst, ?_⟩, fun h => h.alloc unused pos shared element,
        Tracks.idle (op := some (.memory (.alloc ⟨c.next, n, 0, n, shared, element⟩)))
          ?_ (fun _ _ e => e)⟩
      · exact Keeps.retained (keeps_fresh unused (.view ⟨c.next, n, 0, n, shared, element⟩))
      · simp [Owner, lookup_set]
      · exact names_passive (b := .view ⟨c.next, n, 0, n, shared, element⟩) (empty_unused (c := c) unused) rfl
  | launch job src worker arg =>
    simp only [execute, bind_ok, pure_ok, Prod.mk.injEq] at ok
    obtain ⟨v, hv, _, avail, _, issue, rfl, rfl⟩ := ok
    obtain ⟨unused, w, rfl⟩ := issue_ok issue
    have own := view_ok hv
    let binding := Binding.pending c.next (.task v) .writer
    refine ⟨Nat.le_succ _, ?_, ⟨rfl, rfl, avail, src, job, own, ?_⟩, ?_, ?_⟩
    · exact Keeps.retained (keeps_fresh (c := c) unused binding)
    · simp [lookup_set]
    · intro m h
      exact (h.lend (val := binding) unused (by simp [binding]) rfl own (within_self h own)
        avail).clock rfl (Nat.le_succ _)
    · intro s t h change
      obtain ⟨fresh, rfl⟩ := change
      change Match (names (c.set job binding)) _
      rw [names_set]
      exact h.issue (empty_unused (c := c) unused) fresh (.task v)
  | startRead job src =>
    simp only [execute, bind_ok] at ok
    obtain ⟨v, hv, ok⟩ := ok
    split at ok <;> try contradiction
    simp only [bind_ok] at ok
    obtain ⟨_, avail, _, _, ok⟩ := ok
    split at ok <;> try contradiction
    next missing =>
      cases ok
      have unused := Option.isNone_iff_eq_none.mp missing
      have own := view_ok hv
      let binding := Binding.inputRead c.next v (visibleJob job)
      refine ⟨Nat.le_succ _, ?_, ⟨rfl, rfl, avail, src, inputKey job, visibleJob job, own, ?_⟩, ?_, ?_⟩
      · exact Keeps.retained (keeps_fresh (c := c) unused binding)
      · simp [lookup_set]
      · intro m h
        exact (h.lend (val := binding) unused (by simp [binding]) rfl own (within_self h own)
          avail).clock rfl (Nat.le_succ _)
      · intro s t h change
        obtain ⟨fresh, rfl⟩ := change
        change Match (names (c.set (inputKey job) binding)) _
        rw [names_set]
        exact h.issue (empty_unused (c := c) unused) fresh (.inputRead v)
  | stencil job dest worker =>
    rw [execute] at ok
    split at ok <;> try contradiction
    obtain ⟨v, hv, ok⟩ := bind_ok.mp ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    simp only [bind_ok, pure_ok, Prod.mk.injEq] at ok
    obtain ⟨_, avail, _, issue, rfl, rfl⟩ := ok
    obtain ⟨unused, w, rfl⟩ := issue_ok issue
    have own := view_ok hv
    let binding := Binding.pending c.next (.task v) .writer
    refine ⟨Nat.le_succ _, ?_, ⟨rfl, rfl, avail, dest, job, own, ?_⟩, ?_, ?_⟩
    · exact Keeps.retained (keeps_fresh (c := c) unused binding)
    · simp [lookup_set]
    · intro m h
      exact (h.lend (val := binding) unused (by simp [binding]) rfl own (within_self h own)
        avail).clock rfl (Nat.le_succ _)
    · intro s t h change
      obtain ⟨fresh, rfl⟩ := change
      change Match (names (c.set job binding)) _
      rw [names_set]
      exact h.issue (empty_unused (c := c) unused) fresh (.task v)
  | finishRead job =>
    rw [execute] at ok
    split at ok <;> try contradiction
    next id v saved read =>
      split at ok <;> try contradiction
      next waited =>
        cases ok
        refine ⟨Nat.le_refl _, ?_, trivial, ?_, ?_⟩
        · intro a b found _
          rw [lookup_set]
          by_cases same : a = inputKey job
          · subst a
            have e := Option.some.inj (found.symm.trans read)
            subst b
            exact .inr ⟨.consumed, by simp, .finishRead waited⟩
          · exact .inl (by rw [ite_eq_right same]; exact found)
        · intro m h
          exact h.drop (a := inputKey job) (by simp [Owner, read]) (by simp) rfl
        · intro s t h change
          have prev : names c (inputKey job) = some (id, .inputRead v) := by
            simp [names, read, ofBinding]
          rw [names_set, show t = put s id none from change]
          exact h.clear prev
  | borrow name src access args =>
    simp only [execute, bind_ok, pure_ok, Prod.mk.injEq] at ok
    obtain ⟨v, hv, sel, _, _, avail, _, evt, _, defn, rfl, rfl⟩ := ok
    obtain ⟨w, rfl⟩ := event_ok evt
    obtain ⟨unused, rfl⟩ := define_ok defn
    have own := view_ok hv
    let binding := Binding.window c.next sel.window
    refine ⟨Nat.le_succ _, ?_, ⟨rfl, rfl, avail, src, v, name, own, sel.within, ?_⟩, ?_, ?_⟩
    · exact Keeps.retained (keeps_fresh (c := c) unused binding)
    · simp [lookup_set]
    · intro m h
      exact (h.lend (val := binding) unused (by simp [binding]) rfl own sel.within avail).clock
        rfl (Nat.le_succ _)
    · intro s t h change
      obtain ⟨fresh, rfl⟩ := change
      change Match (names (c.set name binding)) _
      rw [names_set]
      exact h.issue (empty_unused (c := c) unused) fresh (.window sel.window)
  | release name =>
    rw [execute] at ok
    split at ok
    next v own =>
      split at ok <;> try contradiction
      next full =>
        simp only [bind_ok, pure_ok, Prod.mk.injEq] at ok
        obtain ⟨_, avail, rfl, rfl⟩ := ok
        simp only [Bool.and_eq_true, beq_iff_eq] at full
        refine ⟨Nat.le_refl _, ?_, ⟨name, v, own, rfl, full.1, full.2, avail, ?_⟩,
          fun h => h.free own full.1 full.2 avail,
          Tracks.idle (op := some (.memory (.free v.region)))
            (names_passive (empty_owner own) rfl) (fun _ _ e => e)⟩
        · intro a b found lock
          exact .inl (by rw [lookup_set, ite_eq_right (owner_ne own found lock)]; exact found)
        · simp [lookup_set]
    next =>
      obtain ⟨⟨id, _, _⟩, _, ok⟩ := bind_ok.mp ok
      simp only [bind_ok, pure_ok, Prod.mk.injEq] at ok
      obtain ⟨_, access, rfl, rfl⟩ := ok
      exact (Frame.access access).preserves trivial (fun _ => rfl) (fun _ _ e => e)
  | close name =>
    obtain ⟨⟨ctx, cmd⟩, close, ok⟩ := bind_ok.mp ok
    cases ok
    exact close_preserves close
  | wait job dest =>
    obtain ⟨⟨ctx, cmd⟩, wait, ok⟩ := bind_ok.mp ok
    cases ok
    exact wait_preserves wait
  | spawn job worker arg target ty =>
    simp only [execute, bind_ok, pure_ok, Prod.mk.injEq] at ok
    obtain ⟨_, issue, rfl, rfl⟩ := ok
    exact ((Frame.withType c ty).trans (Frame.issue (token := .group target)
      (by simp) issue)).preserves trivial (fun _ => rfl) (fun _ _ e => e)
  | exchange job src field dir =>
    simp only [execute, bind_ok, pure_ok, Prod.mk.injEq] at ok
    obtain ⟨u, read, _, issue, rfl, rfl⟩ := ok
    have start := (Frame.access read).trans (Frame.withType u (u.typeOf field))
    exact (start.trans (Frame.issue (token := .request src)
      (by simp) issue)).preserves trivial (fun _ => rfl) (fun _ _ e => e)
  | shardSum dst src =>
    simp only [execute, bind_ok, pure_ok, Prod.mk.injEq] at ok
    obtain ⟨v, own, _, avail, _, defn, rfl, rfl⟩ := ok
    exact (Frame.field defn).preserves ⟨⟨src, view_ok own⟩, avail⟩ (fun _ => rfl) (fun _ _ e => e)
  | shardFill dst id =>
    simp only [execute, bind_ok, pure_ok, Prod.mk.injEq] at ok
    obtain ⟨v, own, _, avail, rfl, rfl⟩ := ok
    exact (Frame.refl _).preserves ⟨⟨dst, view_ok own⟩, avail⟩ (fun _ => rfl) (fun _ _ e => e)
  | fieldAdd dst field _ | reduce dst field =>
    simp only [execute, bind_ok, pure_ok, Prod.mk.injEq] at ok
    obtain ⟨_, defn, rfl, rfl⟩ := ok
    exact (Frame.field defn).preserves trivial (fun _ => rfl) (fun _ _ e => e)
  | fpField dst field _ ty _ | fpReduce dst field ty | reduceMax dst field ty
  | windowMax dst field _ ty | broadcast dst field ty | sum dst field _ ty =>
    simp only [execute, bind_ok, pure_ok, Prod.mk.injEq] at ok
    obtain ⟨_, defn, rfl, rfl⟩ := ok
    exact ((Frame.withType c ty).trans (Frame.field defn)).preserves trivial
      (fun _ => rfl) (fun _ _ e => e)
  | print | put | add =>
    cases ok
    exact (Frame.refl _).preserves trivial (fun _ => rfl) (fun _ _ e => e)

end LLVOS.Ownership
