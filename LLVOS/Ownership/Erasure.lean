module

public import LLVOS.Ownership.Interval
public import LLVOS.Ownership.NumericStep

@[expose] public section

/-! Align the real source verifier with replay of the *same* numeric image.
    A source step emits zero or one numeric instruction. -/

namespace LLVOS.Ownership
open Verify

variable {src : Parser.Source} {prog : CheckedProgram} {s t : State}
  {pre rest : List Parser.Line} {line : Parser.Line} {env env' : Check.Env}
  {op : Option Op}

structure Aligned (prog : CheckedProgram) (s : State) (env : Check.Env) : Prop where
  replay : Check.run prog.program #[] 0 s.code.toList = .ok env
  sound : Numeric.Sound env (heap s)

theorem Cut.align (h : Cut src prog pre s) : ∃ env, Aligned prog s env := by
  obtain ⟨_, eq⟩ := h.erased
  obtain ⟨env, replay, sound⟩ := Numeric.checked_prefix eq
  exact ⟨env, replay, sound⟩

/-- Both checks act on the same range before issuing a task or a Window.
    An erased partition leaves the entire numeric environment intact. -/
def Replayed (prog : CheckedProgram) (env env' : Check.Env) : Option Op → Prop
  | none => env' = env
  | some cmd => Check.step prog.program env cmd = .ok env' ∧ Numeric.Granted env cmd

theorem Aligned.previous (after : Aligned prog t env')
    (out : t = s.record (t.context, op)) :
    ∃ env, Aligned prog s env ∧ Replayed prog env env' op := by
  have code := congrArg (fun u => u.code.toList) out
  rw [record_code] at code
  have replay := after.replay
  rw [code] at replay
  obtain ⟨env, head, tail⟩ := Numeric.cut replay
  have before : Aligned prog s env := ⟨head, Numeric.initial.run head⟩
  refine ⟨env, before, ?_⟩
  cases op with
  | none => cases tail; rfl
  | some cmd =>
    simp only [Option.toList, Check.run] at tail
    split at tail <;> try contradiction
    next t one =>
      cases tail
      exact ⟨one, (before.sound.step one).2⟩

/-- One arbitrary source line in a successfully verified program.
    `Preserves.issued` and `Replayed` share the very same `op`. -/
theorem verify_step (ok : verify src = .ok prog) (cut : src.boot = pre ++ line :: rest) :
    ∃ s t op env env', Cut src prog pre s ∧ step src s line = .ok t ∧
      Cut src prog (pre ++ [line]) t ∧ t = s.record (t.context, op) ∧
      Preserves s.context t.context op ∧ Aligned prog s env ∧ Aligned prog t env' ∧
      Replayed prog env env' op := by
  obtain ⟨u, all, _, same⟩ := verify_run ok
  rw [cut, run_append] at all
  obtain ⟨s, first, remaining⟩ := bind_ok.mp all
  have before : Cut src prog pre s :=
    ⟨first, run_safe initial_safe first, by rw [same]; exact run_code remaining⟩
  rw [run] at remaining
  obtain ⟨t, one, last⟩ := bind_ok.mp remaining
  have after : Cut src prog (pre ++ [line]) t := by
    refine ⟨?_, step_safe before.safe one, by rw [same]; exact run_code last⟩
    rw [run_append, first]
    simp [run, one, Except.bind]
  obtain ⟨op, out, rules⟩ := step_effect one
  obtain ⟨env', h⟩ := after.align
  obtain ⟨env, g, paired⟩ := h.previous out
  exact ⟨s, t, op, env, env', before, one, after, out, rules, g, h, paired⟩

/-- A raw checked image also finishes without allocation or loan slots. -/
theorem Numeric.checked_end (prog : CheckedProgram) :
    ∃ env, Check.run prog.program #[] 0 prog.program.ops.toList = .ok env ∧
      regions env = empty ∧ ∀ i l, ¬HeldAt env i l := by
  obtain ⟨env, run, clean⟩ := Check.validate_run prog.verified
  have slot {i : Nat} {x} (hi : env[i]? = some x) : allocation x = none ∧ x.loan = none := by
    obtain ⟨bound, rfl⟩ := Array.getElem?_eq_some_iff.mp hi
    have none := clean _ (Array.getElem_mem bound)
    generalize env[i] = x at none ⊢
    cases x <;> first | exact ⟨rfl, rfl⟩ | contradiction
  refine ⟨env, run, ?_, ?_⟩
  · funext i
    cases hi : env[i]? with
    | none => simp [regions, empty, hi]
    | some x => simp [regions, empty, hi, (slot hi).1]
  · intro i l held
    obtain ⟨x, hi, live⟩ := Option.bind_eq_some_iff.mp held
    rw [(slot hi).2] at live
    contradiction

/-- The terminal cut has no owner or outstanding loan in either checker. -/
theorem verify_end (ok : verify src = .ok prog) :
    ∃ t env, Cut src prog src.boot t ∧ Aligned prog t env ∧
      heap t = empty ∧ (∀ k v, ¬Owner t.context k v) ∧ (∀ k l, ¬Held t.context k l) ∧
      ∀ i l, ¬Numeric.HeldAt env i l := by
  obtain ⟨t, ran, _, code⟩ := verify_run ok
  have h : Cut src prog src.boot t :=
    ⟨ran, run_safe initial_safe ran, ⟨[], by simp [code]⟩⟩
  obtain ⟨env, replay, gone, clear⟩ := Numeric.checked_end prog
  rw [code] at replay
  have a : Aligned prog t env := ⟨replay, Numeric.initial.run replay⟩
  have eq : heap t = empty := a.sound.regions_eq.symm.trans gone
  have absent (i) : heap t i = none := by rw [eq]; rfl
  exact ⟨t, env, h, a, eq,
    fun _ v own => (h.safe.inaccessible (absent v.region)).1 own rfl,
    fun _ l loan => (h.safe.inaccessible (absent l.view.region)).2 loan rfl, clear⟩

theorem Replayed.change (h : Replayed prog env env' op) (before : Aligned prog s env) :
    Tickets.Change (Tickets.sites env) (Tickets.sites env') op := by
  cases op with
  | none => exact congrArg Tickets.sites h
  | some o => exact (before.sound.transition h.1).2.2

/-- Induct from the end of the requested prefix. The numeric predecessor
    is fixed by the source code already emitted, even at an erased step. -/
theorem Aligned.tickets (a : Aligned prog s env) (ran : run src initial pre = .ok s) :
    Tickets.Match (Tickets.names s.context) (Tickets.sites env) := by
  suffices ∀ (rev : List Parser.Line) {u e}, Aligned prog u e →
      run src initial rev.reverse = .ok u →
      Tickets.Match (Tickets.names u.context) (Tickets.sites e) from
    this pre.reverse a (by simpa using ran)
  intro rev
  induction rev with
  | nil =>
    intro u e h run
    cases run
    have replay := h.replay
    cases replay
    exact Tickets.initial
  | cons line rev ih =>
    intro u e h ran
    rw [List.reverse_cons, run_append] at ran
    obtain ⟨before, first, last⟩ := bind_ok.mp ran
    rw [run] at last
    obtain ⟨after, step, last⟩ := bind_ok.mp last
    cases last
    obtain ⟨op, out, preserved⟩ := step_effect step
    obtain ⟨prior, aligned, paired⟩ := h.previous out
    exact preserved.tracks (ih aligned first) (paired.change aligned)

theorem Numeric.held_iff {i : Nat} {l : Loan} :
    HeldAt env i l ↔ ∃ q, Tickets.sites env i = some q ∧ q.loan = l := by
  have eq : (Tickets.sites env i).map Tickets.Ticket.loan = env[i]?.bind Check.Slot.loan := by
    unfold Tickets.sites
    cases env[i]? with
    | none => rfl
    | some b => exact Tickets.ofSlot_loan b
  rw [HeldAt, ← eq, Option.map_eq_some_iff]

/-- Every live numeric loan has exactly the named origin recovered at this
    cut. Equal read ranges held by different sites are never coalesced. -/
theorem Aligned.loans (a : Aligned prog s env) (h : Cut src prog pre s) :
    ∃ key : Nat → String, ∀ name loan,
      Held s.context name loan ↔ ∃ i, Numeric.HeldAt env i loan ∧ name = key i := by
  obtain ⟨key, pairs⟩ := a.tickets h.reached
  refine ⟨key, ?_⟩
  intro name loan
  simp only [Tickets.held_iff, Numeric.held_iff, pairs]
  constructor
  · rintro ⟨i, q, ⟨site, named⟩, same⟩
    exact ⟨i, ⟨q, site, same⟩, named⟩
  · rintro ⟨i, ⟨q, site, same⟩, named⟩
    exact ⟨i, q, ⟨site, named⟩, same⟩

theorem Aligned.backed (a : Aligned prog s env) (h : Cut src prog pre s)
    {i l} (held : Numeric.HeldAt env i l) :
    ∃ name v, Owner s.context name v ∧ Within l.view v := by
  obtain ⟨key, same⟩ := a.loans h
  exact h.safe.backed ((same (key i) l).mpr ⟨i, held, rfl⟩)

theorem Numeric.reserve_iff (v : Slice) (mode : Right) :
    Check.reserve env v mode = .ok () ↔ Admits env ⟨v, mode⟩ := by
  refine ⟨reserve_ok, ?_⟩
  intro h
  have bound : Bounded (regions env) v := h.bounded
  obtain ⟨slot, region, metadata⟩ := Option.bind_eq_some_iff.mp bound.1
  have atRegion : env[v.region]? = some (.region v.total v.shared) := by
    cases slot <;> try contradiction
    cases metadata
    exact region
  have clear : env.all (fun s => s.loan.all (Loan.mk v mode).compatible) = true := by
    apply Array.all_eq_true.mpr
    intro i hi
    cases loan : env[i].loan with
    | none => rfl
    | some l => exact h.compatible (k := i) (x := l) (by simp [HeldAt, hi, loan])
  simp [Check.reserve, atRegion, bound.2.1, bound.2.2, clear]
  rfl

/-- The conflict checks agree in both directions for *any* proposed
    slice, once numeric allocation bounds are taken into account.
    A source operation additionally requires its named parent. -/
theorem Aligned.reserve_iff (a : Aligned prog s env) (h : Cut src prog pre s)
    (v : Slice) (mode : Right) :
    Check.reserve env v mode = .ok () ↔
      Bounded (heap s) v ∧ s.context.available ⟨v, mode⟩ = .ok () := by
  rw [Numeric.reserve_iff, h.safe.available_iff, ← a.sound.regions_eq]
  obtain ⟨key, loans⟩ := a.loans h
  constructor
  · intro admitted
    refine ⟨admitted.bounded, ?_⟩
    intro name y held
    obtain ⟨i, found, _⟩ := (loans name y).mp held
    exact admitted.compatible found
  · rintro ⟨bounded, clear⟩
    refine ⟨bounded, ?_⟩
    intro i y held
    exact clear (key i) y ((loans (key i) y).mpr ⟨i, held, rfl⟩)

/-- The ticket status matters. In particular a returned additive loan
    remains protected, yet cannot be recovered as an open handle. -/
theorem Aligned.open_window (a : Aligned prog s env) (h : Cut src prog pre s)
    {id : Nat} {w : Window} (openAt : env[id]? = some (.window w)) :
    ∃ name, s.context.env.lookup name = some (.window id w) ∧
      Held s.context name ⟨w.view, w.right⟩ := by
  obtain ⟨key, pairs⟩ := a.tickets h.reached
  have named := (pairs (key id) id (.window w)).mpr
    ⟨by simp [Tickets.sites, openAt, Tickets.ofSlot], rfl⟩
  obtain ⟨b, found, slot⟩ := Option.bind_eq_some_iff.mp named
  have eq : b = .window id w := by
    cases b <;> simp [Tickets.ofBinding] at slot
    case pending _ token _ => cases token <;> simp at slot
    case window i x => simp [slot.1, slot.2]
  subst b
  exact ⟨_, found, by simp [Held, found, Binding.loan]⟩

end LLVOS.Ownership
