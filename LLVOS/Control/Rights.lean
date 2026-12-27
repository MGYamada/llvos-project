module

@[expose] public section

/-! A projected receive obligation is keyed by the complete decision and
    the receiving rank. Notification and posting a receive produce no
    Receipt. Only the matching completed receive can remove a right. -/

namespace LLVOS.Control.Rights

structure Notice where
  choice : Nat
  generation : Nat
  owner : Nat
  value : UInt64
  deriving DecidableEq, Inhabited, Repr

structure Receipt where
  notice : Notice
  rank : Nat
  deriving DecidableEq, Inhabited, Repr

def settle (d : Notice) (pending : List Nat) : List Receipt → Option (List Nat)
  | [] => some pending
  | r :: rs =>
    if r.notice = d ∧ r.rank ∈ pending then settle d (pending.erase r.rank) rs
    else none

/-- Successful synchronization returns the fresh generation and the one
    result that all participating ranks may now use. -/
def resume (d : Notice) (members : List Nat) (history : List Receipt) : Option (Nat × UInt64) :=
  if settle d members history = some [] then some (d.generation + 1, d.value) else none

variable {d : Notice} {members pending : List Nat} {history : List Receipt}

/-- Exact accounting at any cut. Each receipt accounts for one removed
    right, including when two rounds have identical payloads. -/
theorem conservation (h : settle d members history = some pending) :
    members.Perm (history.map Receipt.rank ++ pending) ∧
    ∀ r ∈ history, r.notice = d := by
  induction history generalizing members with
  | nil =>
    cases h
    exact ⟨List.Perm.refl _, by simp⟩
  | cons r rs ih =>
    rw [settle] at h
    split at h
    · next ok =>
        obtain ⟨perm, valid⟩ := ih h
        exact ⟨(List.perm_cons_erase ok.2).trans (perm.cons _), by simpa [ok.1] using And.intro ok.1 valid⟩
    · contradiction

theorem complete (all : members.Perm (history.map Receipt.rank))
    (valid : ∀ r ∈ history, r.notice = d) : settle d members history = some [] := by
  induction history generalizing members with
  | nil => simp [settle, all.eq_nil]
  | cons r rs ih =>
    have present : r.rank ∈ members := all.mem_iff.mpr (by simp)
    rw [settle, ite_eq_left ⟨valid r (by simp), present⟩]
    exact ih ((List.perm_cons_erase present).symm.trans all).cons_inv
      fun s h => valid s (by simp [h])

theorem resume_iff {next : Nat} {x : UInt64} :
    resume d members history = some (next, x) ↔
    members.Perm (history.map Receipt.rank) ∧ (∀ r ∈ history, r.notice = d) ∧
      next = d.generation + 1 ∧ x = d.value := by
  constructor
  · intro h
    unfold resume at h
    split at h
    · next done =>
        obtain ⟨all, valid⟩ := conservation done
        cases h
        exact ⟨by simpa using all, valid, rfl, rfl⟩
    · contradiction
  · rintro ⟨all, valid, rfl, rfl⟩
    exact ite_eq_left (complete all valid)

theorem exactly_once (distinct : members.Nodup) {next x}
    (h : resume d members history = some (next, x)) :
    (history.map Receipt.rank).Nodup ∧
    (∀ r, r ∈ history.map Receipt.rank ↔ r ∈ members) ∧
    (∀ r ∈ history, r.notice.value = x ∧ r.notice.generation + 1 = next) := by
  obtain ⟨all, valid, rfl, rfl⟩ := resume_iff.mp h
  exact ⟨all.nodup distinct, fun _ => all.mem_iff.symm, fun r hr => by simp [valid r hr]⟩

/-- Delivery order only changes intermediate pending sets. -/
theorem reorder {other : List Receipt} (order : history.Perm other) :
    resume d members history = resume d members other := by
  apply Option.ext
  rintro ⟨next, x⟩
  rw [resume_iff, resume_iff]
  have perms := order.map Receipt.rank
  exact and_congr ⟨(·.trans perms), (·.trans perms.symm)⟩
    (and_congr ⟨fun h r hr => h r (order.mem_iff.mpr hr),
      fun h r hr => h r (order.mem_iff.mp hr)⟩ Iff.rfl)

end LLVOS.Control.Rights
