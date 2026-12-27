module

public import LLVOS.Ownership

@[expose] public section

/-! A checked edge can rename resource handles and forget owned fields.
    The partition of live allocations and individual loan identities must
    be transported in both directions. This proof also covers split/merge,
    which are erased before the numeric checker runs. -/

namespace LLVOS.Control.Names
open Verify Ownership

deriving instance DecidableEq for Loan
deriving instance DecidableEq for Completion
deriving instance DecidableEq for Verify.Binding

abbrev Map := String → String

def valid (t : Context) (f g : Map) (key : String) (b : Binding) : Bool :=
  match b with
  | .view v => decide (t.env.lookup (f key) = some (.view v) ∧ g (f key) = key ∧ v.region < t.next)
  | _ => match b.loan with
    | none => true
    | some l => decide ((t.env.lookup (f key)).bind Binding.loan = some l ∧ g (f key) = key)

def check (c t : Context) (f g : Map) : Bool :=
  c.env.table.toList.all fun p => valid t f g p.1 p.2.2

variable {c t : Context} {f g : Map} {name : String} {v : Slice} {l : Loan} {m : Heap}

theorem found (h : check c t f g) {b : Binding} (mem : c.env.lookup name = some b) :
    valid t f g name b := by
  obtain ⟨⟨i, b⟩, eq, rfl⟩ := Option.map_eq_some_iff.mp mem
  exact List.all_eq_true.mp h (name, i, b) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr eq)

theorem owner (h : check c t f g) (o : Owner c name v) :
    Owner t (f name) v ∧ g (f name) = name ∧ v.region < t.next := by
  unfold Owner
  exact of_decide_eq_true (found h o)

theorem held (h : check c t f g) (a : Held c name l) :
    Held t (f name) l ∧ g (f name) = name := by
  obtain ⟨b, old, loan⟩ := Option.bind_eq_some_iff.mp a
  have x := found h old
  cases b <;> first | contradiction | simpa [valid, loan, Held] using x

def Positive (m : Heap) := ∀ {r d}, m r = some d → 0 < d.1

/-- The allocation counter can be reset at a loop header. All surviving
    regions must precede that counter in the destination context. -/
theorem transport (forward : check c t f g) (backward : check t c g f)
    (ok : Safe c m) (pos : Positive m) : Safe t m := by
  constructor
  · intro r d live
    obtain ⟨_, v, o, eq, _⟩ := ok.cover live (pos live)
    exact eq ▸ (owner forward o).2.2
  · intro k v o
    exact ok.bounds (owner backward o).1
  · intro r d i live inside
    obtain ⟨k, v, o, hit⟩ := ok.cover live inside
    exact ⟨f k, v, (owner forward o).1, hit⟩
  · rintro r i a b ⟨v, oa, ha⟩ ⟨w, ob, hb⟩
    obtain ⟨first, fa, _⟩ := owner backward oa
    obtain ⟨second, fb, _⟩ := owner backward ob
    have same := ok.unique (r := r) (i := i) ⟨_, first, ha⟩ ⟨_, second, hb⟩
    exact fa.symm.trans ((congrArg f same).trans fb)
  · intro a x l
    obtain ⟨k, v, o, sub⟩ := ok.backed (held backward l).1
    exact ⟨f k, v, (owner forward o).1, sub⟩
  · intro a b x y hx hy ne
    obtain ⟨lx, kx⟩ := held backward hx
    obtain ⟨ly, ky⟩ := held backward hy
    exact ok.compatible lx ly fun same => ne (kx.symm.trans ((congrArg f same).trans ky))
  · exact t.env.distinct

private theorem positive_step {op : Option Op} (step : Preserves c t op)
    (ok : Safe c m) (pos : Positive m) : Positive (post m op) := by
  intro r d live
  cases op with
  | none => exact pos live
  | some op =>
    cases op <;> try exact pos live
    case memory op =>
      cases op <;> try exact pos live
      case free =>
        simp only [post, Option.elim, update] at live
        split at live
        · contradiction
        · exact pos live
      case alloc v =>
        obtain ⟨_, _, k, o⟩ := step.issued
        have bounds := (step.safe ok).bounds o
        simp only [post, Option.elim, update] at live
        split at live
        · cases live
          have end_ := bounds.2.2
          have nonempty := bounds.2.1
          simp only [Slice.stop] at end_
          dsimp
          omega
        · exact pos live

/-- Finite control prefixes can include arbitrarily many back edges. A
    source action uses the same executable step as the linear verifier. -/
inductive Prefix : Context → Heap → Prop
  | entry : Prefix initial.context empty
  | clock {c t : Context} {m : Heap} (prior : Prefix c m) (env : t.env = c.env)
      (next : c.next ≤ t.next) : Prefix t m
  | edge {c t : Context} {m : Heap} {f g : Map} (prior : Prefix c m)
      (forward : check c t f g) (backward : check t c g f) :
      Prefix t m
  | instruction {s t : State} {src : Parser.Source} {line : Parser.Line} {m : Heap} {op : Option Op}
      (prior : Prefix s.context m)
      (ran : Verify.step src s line = .ok t) (effect : Preserves s.context t.context op) :
      Prefix t.context (post m op)

theorem Prefix.safe (h : Prefix c m) : Safe c m ∧ Positive m := by
  induction h with
  | entry => exact ⟨initial_safe, by simp [Positive, empty]⟩
  | clock _ env next ih => exact ⟨ih.1.clock env next, ih.2⟩
  | edge _ f g ih => exact ⟨transport f g ih.1 ih.2, ih.2⟩
  | instruction _ _ effect ih =>
    exact ⟨effect.safe ih.1, positive_step effect ih.1 ih.2⟩

theorem Prefix.step {s t : State} {src line} (h : Prefix s.context m)
    (ran : Verify.step src s line = .ok t) :
    ∃ op cmd, t = s.record (line.number, cmd) (t.context, op) ∧ Prefix t.context (post m op) := by
  obtain ⟨op, cmd, eq, ok⟩ := step_effect ran
  exact ⟨op, cmd, eq, .instruction h ran ok⟩

theorem Prefix.unique (h : Prefix c m) {r d i} (live : m r = some d) (inside : i < d.1) :
    ∃ k, Owns c k r i ∧ ∀ other, Owns c other r i → other = k :=
  h.safe.1.exactly_one live inside

end LLVOS.Control.Names
