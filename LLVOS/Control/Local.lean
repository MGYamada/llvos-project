module

public import LLVOS.SSA

@[expose] public section

/-! Rank-private buffers have no MPI endpoints. One linear name owns the
    allocation. Only checked, fixed offsets can be addressed. Scalar loads
    may control the local rank, but cannot justify a collective decision. -/

namespace LLVOS.Control.Local
open Lean

inductive Op where
  | alloc (id words : Nat)
  | store (id offset : Nat) (value : SSA.Value)
  | load (id offset : Nat)
  | free (id : Nat)
  deriving Inhabited, Repr, DecidableEq, FromJson, ToJson

def Op.slot : Op → Nat
  | .alloc id _ | .load id _ | .store id .. | .free id => id

abbrev Owners := List (Nat × Nat)

def check (s : Owners) : Op → Except String Owners
  | .alloc i count =>
    if (s.lookup i).isSome || count == 0 || count ≥ 2^60 then .error "invalid private allocation"
    else .ok ((i, count) :: s)
  | .store i k _ | .load i k =>
    if (s.lookup i).any (k < ·) then .ok s else .error "invalid or out-of-bounds private access"
  | .free i =>
    if (s.lookup i).isSome then .ok (s.eraseP (·.1 == i))
    else .error "release of unavailable private allocation"

def bytes (s : Owners) := (s.map (fun p => 8*p.2)).sum

theorem alloc_fresh {before after : Owners} {id n : Nat}
    (h : check before (.alloc id n) = .ok after) :
    before.lookup id = none ∧ after = (id, n) :: before ∧ bytes after = 8*n + bytes before := by
  simp only [check] at h
  split at h
  · contradiction
  next valid =>
    cases h
    exact ⟨by cases e : before.lookup id <;> simp_all, rfl, by simp [bytes]⟩

theorem access {before after : Owners} {id k : Nat}
    (h : check before (.load id k) = .ok after) :
    before = after ∧ ∃ n, before.lookup id = some n ∧ k < n := by
  simp only [check] at h
  split at h
  next valid =>
    exact ⟨Except.ok.inj h, by cases e : before.lookup id <;> simp_all [Option.any]⟩
  · contradiction

end LLVOS.Control.Local
