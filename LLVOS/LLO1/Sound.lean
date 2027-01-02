module

public import LLVOS.LLO1.Reference

public section

namespace LLVOS.LLO1
namespace Linear

theorem exclusive (a : ABI.Access) :
    compatible .mut a = false ∧ compatible a .mut = false := by cases a <;> decide

theorem sameReduction {a b : ABI.Access} (h : compatible a b = true)
    (r : a.reducing = true) : a = b ∧ b.reducing = true := by
  have e := (Bool.and_eq_true_iff.mp h).1
  obtain rfl := eq_of_beq e
  exact ⟨rfl, r⟩

private theorem removed (id : Nat) (xs : List (Nat × List Loan)) :
    (xs.filter (·.1 != id)).lookup id = none := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    rcases pair with ⟨k, v⟩
    by_cases h : k = id
    · simp [h, ih]
    · simp [h, beq_eq_false_iff_ne.mpr (Ne.symm h), List.lookup, ih]

theorem wait_consumes {s next : State} {id : Nat} (ok : step s (.wait id) = .ok next) :
    (s.pending.lookup id).isSome ∧ next.pending.lookup id = none ∧ next.owners = s.owners := by
  by_cases h : (s.pending.lookup id).isSome = true
  · have he : next = s.wait id := by
      simp [step, h] at ok
      cases ok
      rfl
    subst next
    exact ⟨h, removed id s.pending, rfl⟩
  · by_cases e : (s.owners.lookup id).isSome = true <;> simp [step, h, e] at ok <;> contradiction

theorem no_double_wait {s next : State} {id : Nat} (ok : step s (.wait id) = .ok next) :
    ∀ final, step next (.wait id) ≠ .ok final := by
  intro _ again
  have live := (wait_consumes again).1
  rw [(wait_consumes ok).2.1] at live
  contradiction

theorem returned {s : State} (ok : finish s = .ok ()) :
    s.pending = [] ∧ ∀ owner ∈ s.owners, owner.2.privateLength = none := by
  by_cases h : s.pending.isEmpty = true
  · by_cases openAlloc : s.owners.any (·.2.privateLength.isSome) = true
    · simp [finish, h, openAlloc] at ok
    · exact ⟨by simpa using h, by simpa using openAlloc⟩
  · simp [finish, h] at ok
    contradiction

end Linear

theorem divide_zero (signed rem : Bool) (bits : Nat) (x : UInt64) :
    divide signed rem bits x 0 = .error .division := by
  simp [divide]
  rfl

theorem signed_overflow (rem : Bool) (bits : Nat) :
    divide true rem bits (SSA.signBit bits) (SSA.mask bits) = .error .division := by
  simp [divide]
  rfl

namespace Ref

def View.covers (v : View) (r index : Nat) : Prop :=
  v.root = r ∧ v.start ≤ index ∧ index < v.start + v.length

/-- The actual reference split produces exactly the original interval.
    Each original cell has a unique child and no other cell is acquired. -/
theorem split_partition (v : View) {cut : Nat} (valid : cut < v.length) (r i : Nat) :
    let (a, b) := v.split cut
    (v.covers r i ↔ a.covers r i ∨ b.covers r i) ∧ ¬(a.covers r i ∧ b.covers r i) := by
  simp only [View.split, View.covers]
  omega

theorem staged_private (s : State) (v : View) (ty : SSA.Ty) (op : ABI.Access) (xs : Words) :
    (s.stage v ty op xs).mem = s.mem := by
  simp [State.stage]

theorem failed_wait {s : State} {id : Nat} {message : String}
    (h : s.tickets[id]!.error = some message) :
    s.wait id = .error message := by
  simp [State.wait, h]
  rfl

/-- Appending another contribution starts from the staged value, even
    after earlier tickets in the group have been consumed. -/
theorem stage_next {s : State} {v : View} {g : Group} {xs : Words} {op : ABI.Access}
    (has : s.groups.lookup v = some g) (contributes : xs.isEmpty = false)
    (reduction : op ≠ .mut) (ty : SSA.Ty) :
    (s.stage v ty op xs).groups.lookup v =
      some ⟨g.values.zipWith (combine op ty) xs, g.pending + 1⟩ := by
  simp [State.stage, has, contributes, reduction]

theorem retire_pending {s : State} {v : View} {g : Group}
    (has : s.groups.lookup v = some g) (more : 1 < g.pending) :
    ∃ next, s.retire v = .ok next ∧ next.mem = s.mem ∧
      next.groups.lookup v = some {g with pending := g.pending - 1} := by
  have ne : g.pending ≠ 1 := by omega
  simp [State.retire, has, ne]
  exact ⟨_, rfl, rfl, by simp⟩

theorem retire_last {s : State} {v : View} {g : Group}
    (has : s.groups.lookup v = some g) (last : g.pending = 1) :
    ∃ next, s.retire v = .ok next ∧ next.mem = v.write s.mem g.values ∧
      next.groups = s.groups.filter (·.1 != v) := by
  simp [State.retire, has, last]
  exact ⟨_, rfl, rfl, rfl⟩

theorem zero_budget (f : Function) (args : Words) (views : Array View) (mem : Array Words)
    (caller : Call) : calculate f args views mem 0 caller = .error .limit := by
  simp [calculate]
  rfl

end Ref
end LLVOS.LLO1
