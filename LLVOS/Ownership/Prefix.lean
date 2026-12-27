module

public import LLVOS.Ownership.Step

@[expose] public section

namespace LLVOS.Ownership
open Verify

variable {source : Parser.Source} {s t u : State} {line : Parser.Line}
  {xs rest : List Parser.Line} {prog : CheckedProgram} {text : String}

theorem initialized : Context.event {} .init = .ok initial.context := rfl

theorem mapError_ok {α ε δ : Type} {e : Except ε α} {f : ε → δ} {v : α}
    (r : e.mapError f = .ok v) : e = .ok v := by cases e <;> cases r; rfl

theorem step_executed (ok : step source s line = .ok t) :
    ∃ cmd op, resolve source s.context line.words = .ok cmd ∧
      execute source.system s.context cmd = .ok (t.context, op) ∧
      t = s.record (line.number, cmd) (t.context, op) := by
  unfold step Parser.Line.check at ok
  obtain ⟨cmd, resolved, done_⟩ := bind_ok.mp (mapError_ok (mapError_ok ok))
  obtain ⟨⟨c, op⟩, acted, built⟩ := bind_ok.mp done_
  cases built
  exact ⟨cmd, op, resolved, acted, rfl⟩

theorem step_effect (ok : step source s line = .ok t) :
    ∃ op cmd, t = s.record (line.number, cmd) (t.context, op) ∧ Preserves s.context t.context op := by
  obtain ⟨cmd, op, _, acted, out⟩ := step_executed ok
  exact ⟨op, cmd, out, execute_preserves acted⟩

theorem record_code (s : State) (site : Located) (c : Context) (op : Option Op) :
    (s.record site (c, op)).code.toList = s.code.toList ++ op.toList := by
  cases op <;> simp [State.record]

theorem record_heap (s : State) (site : Located) (c : Context) (op : Option Op) :
    heap (s.record site (c, op)) = post (heap s) op := by
  unfold heap
  rw [record_code, List.foldl_append]
  cases op <;> rfl

theorem step_safe (h : Safe s.context (heap s)) (ok : step source s line = .ok t) :
    Safe t.context (heap t) := by
  obtain ⟨op, _, out, step⟩ := step_effect ok
  have eq := congrArg heap out
  rw [record_heap] at eq
  rw [eq]
  exact step.safe h

theorem run_safe (h : Safe s.context (heap s)) (ok : run source s xs = .ok t) :
    Safe t.context (heap t) := by
  induction xs generalizing s with
  | nil => cases ok; exact h
  | cons l ls ih =>
    rw [run] at ok
    obtain ⟨_, step, rest⟩ := bind_ok.mp ok
    exact ih (step_safe h step) rest

theorem run_append (source : Parser.Source) (s : State) (xs ys : List Parser.Line) :
    run source s (xs ++ ys) = (run source s xs).bind fun t => run source t ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.cons_append, run]
    cases step source s l with
    | error => rfl
    | ok u => exact ih u

theorem run_code (ok : run source s xs = .ok t) :
    ∃ tail, t.code.toList = s.code.toList ++ tail := by
  induction xs generalizing s with
  | nil => cases ok; exact ⟨[], by simp⟩
  | cons l ls ih =>
    rw [run] at ok
    obtain ⟨u, step, rest⟩ := bind_ok.mp ok
    obtain ⟨op, _, out, _⟩ := step_effect step
    obtain ⟨tail, code⟩ := ih rest
    refine ⟨op.toList ++ tail, ?_⟩
    rw [code, out, record_code, List.append_assoc]

/-- A cut is after exactly the chosen source lines. The suffix of numeric
    instructions is existential since a partition emits no instruction. -/
structure Cut (source : Parser.Source) (prog : CheckedProgram) (xs : List Parser.Line)
    (s : State) : Prop where
  reached : run source initial xs = .ok s
  safe : Safe s.context (heap s)
  erased : ∃ tail, prog.program.ops.toList = s.code.toList ++ tail

theorem verify_run (ok : verify source = .ok prog) :
    ∃ t, run source initial source.boot = .ok t ∧ t.shutdown = .ok () ∧
      prog.program.ops = t.code := by
  obtain ⟨t, run, done_⟩ := bind_ok.mp ok
  obtain ⟨_, closed, checked⟩ := bind_ok.mp done_
  exact ⟨t, mapError_ok run, closed, congrArg Program.ops (Program.checked_eq (mapError_ok checked))⟩

theorem verify_prefix (ok : verify source = .ok prog) (cut : source.boot = xs ++ rest) :
    ∃ s, Cut source prog xs s := by
  obtain ⟨t, all, _, eq⟩ := verify_run ok
  rw [cut, run_append] at all
  obtain ⟨s, first, last⟩ := bind_ok.mp all
  exact ⟨s, first, run_safe initial_safe first, by rw [eq]; exact run_code last⟩

theorem compile_verified (ok : compile text = .ok prog) :
    ∃ src, Parser.parse text = .ok src ∧ verify src = .ok prog := by
  obtain ⟨src, parsed, verified⟩ := bind_ok.mp (mapError_ok ok)
  exact ⟨src, mapError_ok parsed, verified⟩

/-- Each successful compilation admits a safe cut at every source boundary,
    including before the first line and immediately after the last one. -/
theorem compile_prefix (ok : compile text = .ok prog) :
    ∃ src, Parser.parse text = .ok src ∧
      ∀ pre post, src.boot = pre ++ post → ∃ s, Cut src prog pre s := by
  obtain ⟨src, parsed, checked⟩ := compile_verified ok
  exact ⟨src, parsed, fun _ _ split => verify_prefix checked split⟩

theorem compiled_at (ok : compile text = .ok prog) (parse : Parser.parse text = .ok source)
    (n : Nat) : ∃ s, Cut source prog (source.boot.take n) s := by
  obtain ⟨_, parsed, all⟩ := compile_prefix ok
  cases Except.ok.inj (parsed.symm.trans parse)
  exact all _ (source.boot.drop n) (List.take_append_drop n source.boot).symm

/-- No source instruction skips a numeric boundary. A run can visit the
    same boundary several times when it changes only the partition. -/
theorem run_position {k : Nat} (ok : run source s xs = .ok t)
    (lo : s.code.size ≤ k) (hi : k ≤ t.code.size) :
    ∃ pre post u, xs = pre ++ post ∧ run source s pre = .ok u ∧ u.code.size = k := by
  induction xs generalizing s with
  | nil => cases ok; exact ⟨[], [], t, rfl, rfl, Nat.le_antisymm lo hi⟩
  | cons line ls ih =>
    by_cases already : s.code.size = k
    · exact ⟨[], line :: ls, s, rfl, rfl, already⟩
    rw [run] at ok
    obtain ⟨t', one, rest⟩ := bind_ok.mp ok
    obtain ⟨op, _, out, _⟩ := step_effect one
    have bound : t'.code.size ≤ k := by
      rw [out]
      cases op <;> simp [State.record] <;> omega
    obtain ⟨pre, post, u, split, start, len⟩ := ih rest bound
    exact ⟨line :: pre, post, u, by rw [split]; rfl, by simp [run, one, start, Except.bind], len⟩

theorem verify_numeric_prefix {first last : List Op} (ok : verify source = .ok prog)
    (cut : prog.program.ops.toList = first ++ last) :
    ∃ pre post s, source.boot = pre ++ post ∧ Cut source prog pre s ∧ s.code.toList = first := by
  obtain ⟨t, ran, _, same⟩ := verify_run ok
  have hi : first.length ≤ t.code.size := by
    rw [← same, ← Array.length_toList, cut, List.length_append]
    omega
  obtain ⟨pre, post, s, split, start, len⟩ := run_position ran (Nat.zero_le _) hi
  obtain ⟨u, h⟩ := verify_prefix ok split
  cases Except.ok.inj (start.symm.trans h.reached)
  obtain ⟨tail, code⟩ := h.erased
  have eq := congrArg (List.take first.length) (code.symm.trans cut)
  rw [List.take_left' (by simpa using len : s.code.toList.length = first.length),
    List.take_left] at eq
  exact ⟨pre, post, s, split, h, eq⟩

end LLVOS.Ownership
