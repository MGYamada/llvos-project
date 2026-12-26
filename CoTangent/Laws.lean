module

public import CoTangent.Borrow

public section

namespace CoTangent

/-- The defining equation for the transpose of copy, for any pairing that
    is additive in its second argument. No inner product is assumed. -/
theorem copy_transpose {A B C : Type} [Zero B] [Add B] [Zero C] [Add C]
    (pair : A → B → C) (zero : ∀ x, pair x 0 = 0)
    (add : ∀ x u v, pair x (u + v) = pair x u + pair x v)
    (x : A) (deltas : List B) :
    pullbackCopy (List.zipWith pair (copy deltas.length x) deltas) =
      pair x (pullbackCopy deltas) := by
  induction deltas with
  | nil => exact (zero x).symm
  | cons d ds ih =>
    simp only [List.length_cons, copy, List.replicate_succ, List.zipWith_cons_cons,
      pullbackCopy_cons, add]
    exact congrArg (pair x d + ·) ih

section

variable {α : Type} [Zero α] [Add α]
  [Std.Associative ((· + ·) : α → α → α)]
  [Std.LawfulIdentity ((· + ·) : α → α → α) 0]

theorem pullbackCopy_append (xs ys : List α) :
    pullbackCopy (xs ++ ys) = pullbackCopy xs + pullbackCopy ys := by
  induction xs with
  | nil => exact (Std.LawfulLeftIdentity.left_id (op := (· + ·)) (pullbackCopy ys)).symm
  | cons x xs ih =>
    simp only [List.cons_append, pullbackCopy_cons, ih]
    exact (Std.Associative.assoc (op := (· + ·)) ..).symm

/-- A placement may first sum on each rank, then sum those partials at the
    owner. It must preserve the multiset, including repeated contributions. -/
theorem regroup [Std.Commutative ((· + ·) : α → α → α)]
    (partials : List (List α)) (deltas : List α) (coverage : partials.flatten.Perm deltas) :
    pullbackCopy (partials.map pullbackCopy) = pullbackCopy deltas := by
  have flatten : pullbackCopy (partials.map pullbackCopy) = pullbackCopy partials.flatten := by
    clear coverage
    induction partials with
    | nil => rfl
    | cons xs rest ih =>
      simp only [List.map_cons, List.flatten_cons, pullbackCopy_cons, pullbackCopy_append, ih]
  rw [flatten]
  apply coverage.foldr_eq'
  intro x _ y _ z
  rw [← Std.Associative.assoc (op := (· + ·)), Std.Commutative.comm (op := (· + ·)) y x,
    Std.Associative.assoc (op := (· + ·))]

end

theorem i64_regroup (partials : List (List UInt64)) (deltas : List UInt64)
    (coverage : partials.flatten.Perm deltas) :
    pullbackCopy (partials.map pullbackCopy) = pullbackCopy deltas :=
  regroup partials deltas coverage

end CoTangent
