module

@[expose] public section

/-! Executable resource transitions. The verifier keeps these states in an SSA
    environment. A pending receive owns its destination until wait succeeds. -/

namespace LLVOS

inductive Access where
  | owned
  | readers (extra : Nat) -- one reader plus extra readers
  | writer
  | released
  deriving DecidableEq, Repr

inductive Action where
  | borrowRead | endRead | borrowWrite | endWrite | release
  deriving DecidableEq, Repr

def Access.step : Access → Action → Option Access
  | .owned, .borrowRead => some (.readers 0)
  | .readers k, .borrowRead => some (.readers (k+1))
  | .readers 0, .endRead => some .owned
  | .readers (k+1), .endRead => some (.readers k)
  | .owned, .borrowWrite => some .writer
  | .writer, .endWrite => some .owned
  | .owned, .release => some .released
  | _, _ => none

theorem Access.release_requires_owner (s t : Access) (h : s.step .release = some t) :
    s = .owned ∧ t = .released := by
  cases s <;> simp_all [step]

theorem Access.read_excludes_write (k : Nat) : (readers k).step .borrowWrite = none := rfl

theorem Access.write_exclusive (a : Action) (s : Access) (h : writer.step a = some s) :
    a = .endWrite ∧ s = .owned := by
  cases a <;> simp_all [step]

theorem Access.released_is_final (a : Action) : released.step a = none := by
  cases a <;> rfl

inductive World where
  | cold | active (pending : Nat) | draining (pending : Nat) | finalizing | closed
  deriving DecidableEq, Repr

inductive Event where
  | init | start | complete | drain | finalize | close
  deriving DecidableEq, Repr

namespace World

def step : World → Event → Option World
  | .cold, .init => some (.active 0)
  | .active k, .start => some (.active (k+1))
  | .active (k+1), .complete => some (.active k)
  | .active k, .drain => some (.draining k)
  | .draining (k+1), .complete => some (.draining k)
  | .draining 0, .finalize => some .finalizing
  | .finalizing, .close => some .closed
  | _, _ => none

def trace (s : World) : List Event → Option World
  | [] => some s
  | e :: es => (s.step e).bind fun t => trace t es

theorem finalize_requires_quiescence (s t : World) (h : s.step .finalize = some t) :
    s = .draining 0 ∧ t = .finalizing := by
  cases s with
  | draining k => cases k <;> simp_all [step]
  | _ => simp [step] at h

theorem closed_is_final (e : Event) : closed.step e = none := by cases e <;> rfl

theorem finalize_once (middle rest : List Event) (s : World) :
    trace s (.finalize :: (middle ++ .finalize :: rest)) = none := by
  rw [trace]
  cases h : s.step .finalize with
  | none => rfl
  | some t =>
    obtain ⟨_, rfl⟩ := finalize_requires_quiescence s t h
    cases middle with
    | nil => rfl
    | cons e more =>
      cases e <;> try rfl
      cases more with
      | nil => rfl
      | cons e _ => cases e <;> rfl

end World
end LLVOS
