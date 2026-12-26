module

public import LLVOS.Lifetime.World

@[expose] public section

/-! Replay the same Access machine that checks LLO. Each exchange holds
    one C++ shared reference even when no MPI messages are needed. -/

namespace LLVOS.Lifetime

structure Sample where
  action : Action
  readers : Nat
  deriving DecidableEq, Repr

def readerCount : Access → Nat
  | .readers k => k + 1
  | _ => 0

def accessTrace (s : Access) : List Sample → Option Access
  | [] => some s
  | x :: xs => do
    let next ← s.step x.action
    if readerCount next = x.readers then accessTrace next xs else none

def published (t : Trace) : List Nat :=
  t.toList.filterMap fun e => if e.kind == "field" then some e.handle else none

def sample (id : Nat) (e : Record) : Option Sample := do
  match e.kind, e.args.toList with
  | "read-loan", [src, count] => guard (src == id); return ⟨.borrowRead, count⟩
  | "read-return", [src, count] => guard (src == id); return ⟨.endRead, count⟩
  | "drop", [_] => guard (e.handle == id); return ⟨.release, 0⟩
  | _, _ => none

def samples (t : Trace) (id : Nat) := t.toList.filterMap (sample id)

def Fields (t : Trace) : Prop :=
  ∀ id ∈ published t, accessTrace .owned (samples t id) = some .released

instance (t : Trace) : Decidable (Fields t) := by unfold Fields; infer_instance

theorem access_append (s : Access) (xs ys : List Sample) :
    accessTrace s (xs ++ ys) = (accessTrace s xs).bind (fun a => accessTrace a ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, accessTrace, Option.bind_eq_bind]
    cases s.step x.action with
    | none => rfl
    | some a =>
      by_cases h : readerCount a = x.readers
      · simpa [h] using ih a
      · simp [h]

theorem access_at {pre post : List Sample} {x : Sample}
    (h : accessTrace .owned (pre ++ x :: post) = some .released) :
    ∃ s a, accessTrace .owned pre = some s ∧ s.step x.action = some a ∧
      readerCount a = x.readers ∧ accessTrace a post = some .released := by
  rw [access_append] at h
  cases hp : accessTrace .owned pre with
  | none => simp [hp] at h
  | some s =>
    rw [hp, Option.bind_some, accessTrace] at h
    cases hs : s.step x.action with
    | none => simp [hs] at h
    | some a =>
      by_cases hx : readerCount a = x.readers
      · exact ⟨s, a, rfl, hs, hx, by simpa [hs, hx] using h⟩
      · simp [hs, hx] at h

theorem at_drop {pre post : List Sample}
    (h : accessTrace .owned (pre ++ ⟨.release, 0⟩ :: post) = some .released) :
    accessTrace .owned pre = some .owned ∧ post = [] := by
  obtain ⟨s, a, run, action, _, tail⟩ := access_at h
  obtain ⟨rfl, rfl⟩ := Access.release_requires_owner s a action
  refine ⟨run, ?_⟩
  cases post with
  | nil => rfl
  | cons x xs => simp [accessTrace, Access.released_is_final] at tail

end LLVOS.Lifetime
