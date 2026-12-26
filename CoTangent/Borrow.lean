module

@[expose] public section

/-! A dependency-free contract for the read, write and cotangent modes.
    The caller supplies a reduction identity. It names a destination,
    generation, reduction law and epoch, at the granularity of the caller. -/

namespace CoTangent

inductive Borrow (Group : Type u) where
  | read
  | write
  | accumulate (group : Group)
  deriving Repr, DecidableEq

namespace Borrow

variable {Group : Type u}

def group? : Borrow Group → Option Group
  | .accumulate group => some group
  | _ => none

/-- Test two simultaneous loans on *overlapping* storage. Accumulators
    contribute values. They may neither inspect nor overwrite the running sum. -/
def compatible [DecidableEq Group] : Borrow Group → Borrow Group → Bool
  | .read, .read => true
  | .accumulate a, .accumulate b => decide (a = b)
  | _, _ => false

theorem compatible_iff [DecidableEq Group] (a b : Borrow Group) :
    a.compatible b = true ↔ (a = .read ∧ b = .read) ∨
      ∃ g, a = .accumulate g ∧ b = .accumulate g := by
  cases a <;> cases b <;> simp [compatible, eq_comm]

theorem symmetric [DecidableEq Group] (a b : Borrow Group) :
    a.compatible b = b.compatible a := by
  cases a <;> cases b <;> simp [compatible, eq_comm]

theorem write_exclusive [DecidableEq Group] (a : Borrow Group) :
    write.compatible a = false := by cases a <;> rfl

theorem same_group [DecidableEq Group] (g : Group) :
    (accumulate g).compatible (accumulate g) = true := by simp [compatible]

end Borrow

/-- Copy broadcasts a primal value to every use. The pullback folds one
    contribution per use, with zero for an empty family. A distributed
    implementation may regroup the sum only under the corresponding laws. -/
def copy (n : Nat) (x : α) : List α := List.replicate n x

def pullbackCopy [Zero α] [Add α] (contributions : List α) : α :=
  contributions.foldr (· + ·) 0

@[simp] theorem pullbackCopy_nil [Zero α] [Add α] : pullbackCopy ([] : List α) = 0 := rfl

@[simp] theorem pullbackCopy_cons [Zero α] [Add α] (x : α) (xs : List α) :
    pullbackCopy (x :: xs) = x + pullbackCopy xs := rfl

end CoTangent
