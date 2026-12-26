module

public import FinSystem.Placement

@[expose] public section

/-! A one-sided window selects logical users. The placement partitions
    them into nonempty fibers, one physical participant per active rank. -/

namespace FinSystem.Placement

variable {S T : FinSystem}

def users (φ : Placement S T) (choose : S.Node → Bool) (r : T.Node) :=
  (φ.fiber r).filter choose

def participants (φ : Placement S T) (choose : S.Node → Bool) :=
  (T.nodes.list ()).filter fun r => !(φ.users choose r).isEmpty

theorem participants_nodup (φ : Placement S T) (choose : S.Node → Bool) :
    (φ.participants choose).Nodup :=
  List.Pairwise.filter _ T.nodes.nodup

theorem mem_users (φ : Placement S T) (choose : S.Node → Bool) (x : S.Node) (r : T.Node) :
    x ∈ φ.users choose r ↔ φ.node x = r ∧ choose x = true := by
  simp [users, φ.mem_fiber]

theorem mem_participants (φ : Placement S T) (choose : S.Node → Bool) (r : T.Node) :
    r ∈ φ.participants choose ↔ ∃ x, φ.node x = r ∧ choose x = true := by
  simp only [participants, List.mem_filter, T.nodes.complete, true_and,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, ← mem_users]
  cases φ.users choose r <;> simp

/-- Removing empty fibers preserves the multiset, including many logical
    users on one rank. No assumption about the enumeration order is made. -/
theorem users_partition (φ : Placement S T) (choose : S.Node → Bool) :
    ((φ.participants choose).flatMap (φ.users choose)).Perm
      ((S.nodes.list ()).filter choose) := by
  have skipEmpty (xs : List T.Node) :
      ((xs.filter fun r => !(φ.users choose r).isEmpty).flatMap (φ.users choose)) =
        xs.flatMap (φ.users choose) := by
    induction xs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.filter_cons]
      cases h : φ.users choose r <;> simp [ih, h]
  unfold participants
  rw [skipEmpty]
  have h := φ.partition.filter choose
  rw [List.filter_flatMap] at h
  exact h

end FinSystem.Placement

namespace FinSystem

/-- Count repeated occurrences by owner. Each occurrence contributes to
    one fiber, regardless of how many other fragments share that owner. -/
theorem Enumeration.count_partition {α : Type} [DecidableEq α]
    (world : Enumeration α) (owners : List α) :
    ((world.list ()).map fun rank => owners.count rank).sum = owners.length := by
  have step (x : α) (xs rs : List α) :
      (rs.map fun r => (x :: xs).count r).sum =
        rs.count x + (rs.map fun r => xs.count r).sum := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
      by_cases eq : x = r
      · subst r; simp; omega
      · simp [eq, Ne.symm eq]; omega
  induction owners with
  | nil =>
    simp only [List.count_nil, List.length_nil]
    induction world.list () <;> simp_all
  | cons x xs ih =>
    rw [step, ih, world.nodup.count, ite_eq_left (world.complete x)]
    simp [Nat.add_comm]

end FinSystem
