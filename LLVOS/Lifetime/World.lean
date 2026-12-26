module

public import LLVOS.RankTrace
public import LLVOS.Protocol

@[expose] public section

/-! A rank has one initialization and finalization right. The finalizing
    state spans the actual call, and closing means it returned successfully.
    The proof applies also when a coordinated vote rejects preparation. -/

namespace LLVOS.World

theorem trace_append (s : World) (xs ys : List Event) :
    trace s (xs ++ ys) = (trace s xs).bind (fun t => trace t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.cons_append, trace]
    cases s.step e with
    | none => rfl
    | some t => exact ih t

def boundary : Event → Bool
  | .start | .complete => false
  | _ => true

def passed : World → List Event
  | .cold => []
  | .active _ => [.init]
  | .draining _ => [.init, .drain]
  | .finalizing => [.init, .drain, .finalize]
  | .closed => [.init, .drain, .finalize, .close]

private theorem one_boundary (s : World) (e : Event) {t : World}
    (h : s.step e = some t) :
    s.passed ++ [e].filter boundary = t.passed := by
  cases s with
  | active k | draining k =>
    cases k <;> cases e <;> simp [step] at h <;> subst t <;> rfl
  | _ => cases e <;> simp [step] at h <;> subst t <;> rfl

theorem boundaries {s t : World} {xs : List Event} (h : s.trace xs = some t) :
    s.passed ++ xs.filter boundary = t.passed := by
  induction xs generalizing s with
  | nil => simp [trace] at h; subst t; simp
  | cons x xs ih =>
    rw [trace] at h
    cases hx : s.step x with
    | none => simp [hx] at h
    | some u =>
      rw [show x :: xs = [x] ++ xs by rfl, List.filter_append, ← List.append_assoc, one_boundary s x hx]
      exact ih (by simpa [hx] using h)

theorem once {xs : List Event} (h : trace .cold xs = some .closed) :
    xs.count .init = 1 ∧ xs.count .drain = 1 ∧
    xs.count .finalize = 1 ∧ xs.count .close = 1 := by
  have hb : xs.filter boundary = [.init, .drain, .finalize, .close] := boundaries h
  have count (e : Event) (he : boundary e = true) :
      xs.count e = [.init, .drain, .finalize, .close].count e := by
    rw [← hb, List.count_filter he]
  exact ⟨count .init rfl, count .drain rfl, count .finalize rfl, count .close rfl⟩

theorem before_finalize {pre post : List Event}
    (h : trace .cold (pre ++ .finalize :: post) = some .closed) :
    trace .cold pre = some (.draining 0) ∧ post = [.close] := by
  suffices aux : ∀ s : World, trace s (pre ++ .finalize :: post) = some .closed →
      trace s pre = some (.draining 0) ∧ post = [.close] from aux .cold h
  clear h
  induction pre with
  | nil =>
    intro s h
    rw [List.nil_append, trace] at h
    cases hs : s.step .finalize with
    | none => simp [hs] at h
    | some t =>
      obtain ⟨rfl, rfl⟩ := finalize_requires_quiescence _ _ hs
      refine ⟨rfl, ?_⟩
      change trace .finalizing post = some .closed at h
      cases post with
      | nil => contradiction
      | cons a rest =>
        cases a <;> try contradiction
        cases rest with
        | nil => rfl
        | cons e es => cases e <;> contradiction
  | cons a pre ih =>
    intro s h
    rw [List.cons_append, trace] at h
    rw [trace]
    cases hs : s.step a with
    | none => simp [hs] at h
    | some u =>
      have hu := ih u (by simpa [hs] using h)
      simpa [hs] using hu

end LLVOS.World

namespace LLVOS.Lifetime

abbrev Record := RankTrace.Event
abbrev Trace := RankTrace.Trace

inductive Outcome where
  | success | rejected
  deriving DecidableEq, Repr

def Outcome.lifecycle (p : CheckedProgram) : Outcome → List Event
  | .success => p.program.lifecycle
  | .rejected => [.init, .drain, .finalize, .close]

def abstractEvent (e : Record) : Option Event :=
  match e.kind with
  | "init" => some .init
  | "group" | "read-loan" | "task" | "window" => some .start
  | "waited" | "task-done" | "closed-window" => some .complete
  | "drain" => some .drain
  | "finalize" => some .finalize
  | "finalized" => some .close
  | _ => none

def observed (t : Trace) := t.toList.filterMap abstractEvent

theorem closed {p : CheckedProgram} {result : Outcome} {t : Trace}
    (h : observed t = result.lifecycle p) : World.trace .cold (observed t) = some .closed := by
  rw [h]
  cases result with
  | success => exact p.shutdown
  | rejected => rfl

theorem projected {p : CheckedProgram} {n : Nat}
    {plan : Protocol.Plan (Protocol.system n p.program.layout) n}
    (bound : Protocol.bind p n = .ok plan) {t : Trace}
    (same : observed t = p.program.lifecycle) (r : Fin n) :
    observed t = .init :: (((plan.project r).steps.map Protocol.Step.erase).filterMap Op.event? ++
      [.drain, .finalize, .close]) := by
  rw [same, Protocol.erase_project p plan bound r]
  rfl

end LLVOS.Lifetime
