module

public import LLVOS.Ownership.Interval

@[expose] public section

namespace LLVOS.Ownership
open Verify

variable {s t u : State} {src : Parser.Source} {line : Parser.Line}
  {lines : List Parser.Line} {cmd : Instruction} {k : String} {r : Nat}

def inputs : Instruction → List String
  | .split _ _ old _ => [old]
  | .merge _ a b => [a, b]
  | _ => []

theorem partition_consumes {c d : Context} {op : Option Op} {layout}
    (ok : execute layout c cmd = .ok (d, op)) (old : k ∈ inputs cmd) :
    op = none ∧ d.env.lookup k = some .consumed := by
  cases cmd <;> try contradiction
  case split a b src n =>
    simp only [inputs, List.mem_singleton] at old
    subst k
    simp only [execute, bind_ok] at ok
    obtain ⟨v, view, _, _, _, _, rest⟩ := ok
    split at rest <;> try contradiction
    simp only [bind_ok] at rest
    obtain ⟨_, left, _, right, rest⟩ := rest
    split at rest <;> try contradiction
    cases rest
    have inv := view_ok view
    simp [lookup_set, unused_ne (fresh_ok right) inv, unused_ne (fresh_ok left) inv]
  case merge dst a b =>
    simp only [execute, bind_ok] at ok
    obtain ⟨_, left, _, right, rest⟩ := ok
    split at rest <;> try contradiction
    simp only [bind_ok, pure_ok, Prod.mk.injEq] at rest
    obtain ⟨_, _, _, new, rfl, rfl⟩ := rest
    have unused := fresh_ok new
    simp [inputs] at old
    rcases old with rfl | rfl <;>
      simp [lookup_set, unused_ne unused (view_ok left), unused_ne unused (view_ok right)]

/-- Every split/merge input stays consumed all the way through an arbitrary
    later prefix. Numeric replay cannot see the operation itself. -/
theorem partition_retired (ok : step src s line = .ok t)
    (resolved : resolve src s.context line.words = .ok cmd) (old : k ∈ inputs cmd)
    (later : run src t lines = .ok u) :
    t.code = s.code ∧ t.context.env.lookup k = some .consumed ∧
      u.context.env.lookup k = some .consumed := by
  obtain ⟨_, _, parsed, acted, out⟩ := step_executed ok
  cases Except.ok.inj (parsed.symm.trans resolved)
  obtain ⟨rfl, gone⟩ := partition_consumes acted old
  exact ⟨by rw [out]; rfl, gone, consumed_forever later gone⟩

/-- No owner or loan can refer to this ID at any point after a free,
    even if new allocations of the same size are made. -/
theorem after_free (safe : Safe s.context (heap s)) (ok : step src s line = .ok t)
    (freed : t.code.toList = s.code.toList ++ [.memory (.free r)])
    (later : run src t lines = .ok u) :
    heap u r = none ∧ (∀ {name v}, Owner u.context name v → v.region ≠ r) ∧
      (∀ {name l}, Held u.context name l → l.view.region ≠ r) := by
  obtain ⟨op, _, out, rule⟩ := step_effect ok
  have same : op.toList = [Op.memory (.free r)] := by
    apply List.append_cancel_left (as := s.code.toList)
    rw [← freed, out, record_code]
  have eq : op = some (.memory (.free r)) := by
    cases op with
    | none => contradiction
    | some o => simpa using same
  subst op
  obtain ⟨_, v, owner, region, _⟩ := rule.issued
  have old : r < t.context.next := by
    rw [← region]
    exact Nat.lt_of_lt_of_le (safe.fresh (safe.bounds owner).1) rule.next
  have gone : heap t r = none := by
    simp [heap, freed, update]
  have absent := released_forever later old gone
  exact ⟨absent, (run_safe (step_safe safe ok) later).inaccessible absent⟩

end LLVOS.Ownership
