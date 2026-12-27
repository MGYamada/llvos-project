module

public import LLVOS.Ownership.Basic

public section

namespace LLVOS.Ownership
open Verify

variable {c t : Context} {m : Heap} {a b : String} {x y : Loan} {v : Slice}

theorem initial_safe : Safe initial.context (heap initial) := by
  constructor <;> simp [Owner, Owns, Held, initial, heap, empty, Distinct, Environment.active, Environment.lookup]

/-- Changes to scalar fields and execution state can leave the partition
    alone and remove loans. They cannot silently install a new owner. -/
theorem Safe.frame (h : Safe c m) (next : c.next ≤ t.next) (distinct : Distinct t)
    (same : ∀ {k w}, Owner t k w ↔ Owner c k w)
    (subset : ∀ {k l}, Held t k l → Held c k l) :
    Safe t m := by
  have eq {k r i} : Owns t k r i ↔ Owns c k r i := by simp only [Owns, same]
  refine ⟨fun live => Nat.lt_of_lt_of_le (h.fresh live) next, fun own => h.bounds (same.mp own),
    fun live hi => ?_, fun hx hy => h.unique (eq.mp hx) (eq.mp hy), fun l => ?_,
    fun x y => h.compatible (subset x) (subset y), distinct⟩
  · obtain ⟨a, ha⟩ := h.cover live hi
    exact ⟨a, eq.mpr ha⟩
  · obtain ⟨a, v, own, sub⟩ := h.backed (subset l)
    exact ⟨a, v, same.mpr own, sub⟩

theorem Safe.clock (h : Safe c m) (env : t.env = c.env) (next : c.next ≤ t.next) :
    Safe t m := h.frame next (by unfold Distinct; rw [env]; exact h.distinct)
    (by simp [Owner, env]) (by simp [Held, env])

theorem no_owner {k} (none : c.env.lookup k = .none) : ∀ v, ¬Owner c k v :=
  by simp [Owner, none]

theorem replace_owner {k w} {val : Binding} (old : ∀ v, ¬Owner c a v)
    (new : ∀ v, val ≠ .view v) : Owner (c.set a val) k w ↔ Owner c k w := by
  rw [Owner.set_iff]
  by_cases e : k = a
  · simp [e, old, new]
  · simp [e]

theorem Safe.drop (h : Safe c m) {val : Binding} (old : ∀ v, ¬Owner c a v)
    (new : ∀ v, val ≠ .view v) (none : val.loan = .none) :
    Safe (c.set a val) m := by
  apply h.frame (t := c.set a val) (Nat.le_refl _) (h.distinct.set _ _) (replace_owner old new)
  intro k l held
  exact ((Held.set_iff _).mp held).resolve_left (by simp [none]) |>.2

theorem Safe.lend (h : Safe c m) {val : Binding} (unused : c.env.lookup a = none)
    (new : ∀ v, val ≠ .view v) (loan : val.loan = some x)
    (parent : Owner c b v) (sub : Within x.view v) (ok : c.available x = .ok ()) :
    Safe (c.set a val) m := by
  have owners {k w} := @replace_owner c a k w val (no_owner unused) new
  have eq {k r i} : Owns (c.set a val) k r i ↔ Owns c k r i := by simp only [Owns, owners]
  have held {k l} (p : Held (c.set a val) k l) :
      (k = a ∧ l = x) ∨ Held c k l := by
    rcases (Held.set_iff val).mp p with ⟨e, hl⟩ | ⟨_, hl⟩
    · exact .inl ⟨e, Option.some.inj (hl.symm.trans loan)⟩
    · exact .inr hl
  refine ⟨h.fresh, fun own => h.bounds (owners.mp own), fun live hi => ?_,
    fun hx hy => h.unique (eq.mp hx) (eq.mp hy), ?_, ?_, h.distinct.set _ _⟩
  · obtain ⟨a, ha⟩ := h.cover live hi
    exact ⟨a, eq.mpr ha⟩
  · intro k l hl
    rcases held hl with ⟨_, rfl⟩ | prior
    · exact ⟨b, v, owners.mpr parent, sub⟩
    · obtain ⟨j, w, own, hw⟩ := h.backed prior
      exact ⟨j, w, owners.mpr own, hw⟩
  · intro j k l r hl hr different
    rcases held hl with ⟨eq₁, rfl⟩ | left <;> rcases held hr with ⟨eq₂, e⟩ | right
    · exact (different (eq₁.trans eq₂.symm)).elim
    · exact available ok right
    · rw [e, compatible_comm]
      exact available ok left
    · exact h.compatible left right different

theorem Safe.alloc (h : Safe c m) (unused : c.env.lookup a = none)
    {n : Nat} (pos : 0 < n) (shared : Bool) (element : Option ScalarType) :
    let v := Slice.mk c.next n 0 n shared element
    Safe { c.set a (.view v) with next := c.next + 1 } (update m (.memory (.alloc v))) := by
  intro v
  let t := { c.set a (.view v) with next := c.next + 1 }
  have shape {k w} : Owner t k w ↔ (k = a ∧ w = v) ∨ Owner c k w := by
    change Owner (c.set a (.view v)) k w ↔ _
    rw [Owner.set_iff]
    by_cases e : k = a
    · simp [e, no_owner unused, eq_comm]
    · simp [e]
  have prior {k r i} (old : Owns c k r i) : r < c.next := by
    obtain ⟨_, live, _⟩ := h.live old
    exact h.fresh live
  have holds {k l} (hl : Held t k l) : Held c k l := by
    change Held (c.set a (.view v)) k l at hl
    exact ((Held.set_iff _).mp hl).resolve_left (by simp [Binding.loan]) |>.2
  refine ⟨?_, ?_, ?_, ?_, ?_, fun hx hy => h.compatible (holds hx) (holds hy),
    h.distinct.set a (.view v)⟩
  · intro r d live
    change r < c.next + 1
    simp only [update, v] at live
    split at live
    · omega
    · exact Nat.lt_succ_of_lt (h.fresh live)
  · intro k w ow
    rcases shape.mp ow with ⟨_, rfl⟩ | old
    · simp [Bounded, update, v, Slice.stop, pos]
    · obtain ⟨live, size, bound⟩ := h.bounds old
      exact ⟨by simpa [update, v, Nat.ne_of_lt (h.fresh live)] using live, size, bound⟩
  · intro r d i live hi
    simp only [update, v] at live
    split at live
    next eq =>
      cases live
      exact ⟨a, v, shape.mpr (.inl ⟨rfl, rfl⟩), eq.symm, Nat.zero_le _,
        by simpa [v, Slice.stop] using hi⟩
    next =>
      obtain ⟨k, w, hw, hit⟩ := h.cover live hi
      exact ⟨k, w, shape.mpr (.inr hw), hit⟩
  · rintro r i j k ⟨w, ow, hit⟩ ⟨u, ou, inU⟩
    rcases shape.mp ow with ⟨rfl, rfl⟩ | left <;> rcases shape.mp ou with ⟨eq, hu⟩ | right
    · exact eq.symm
    · exact (Nat.ne_of_lt (prior ⟨u, right, inU⟩) hit.1.symm).elim
    · subst u
      exact (Nat.ne_of_lt (prior ⟨w, left, hit⟩) inU.1.symm).elim
    · exact h.unique ⟨w, left, hit⟩ ⟨u, right, inU⟩
  · intro k l hl
    obtain ⟨j, w, own, sub⟩ := h.backed (holds hl)
    exact ⟨j, w, shape.mpr (.inr own), sub⟩

theorem Safe.free (h : Safe c m) (whole : Owner c a v) (start : v.first = 0)
    (size : v.count = v.total) (ok : c.available ⟨v, .write⟩ = .ok ()) :
    Safe (c.set a .consumed) (update m (.memory (.free v.region))) := by
  have gone {k w} (old : Owner c k w) (ne : k ≠ a) : w.region ≠ v.region := by
    intro same
    obtain ⟨live, pos, end_⟩ := h.bounds old
    have metadata := Prod.mk.inj (Option.some.inj
      (live.symm.trans ((congrArg m same).trans (h.bounds whole).1)))
    apply ne
    have startW : w.first < w.stop := by unfold Slice.stop; omega
    exact h.unique (r := w.region) (i := w.first)
      ⟨w, old, rfl, Nat.le_refl _, startW⟩
      ⟨v, whole, same.symm, by omega, by unfold Slice.stop; omega⟩
  have owners {k w} : Owner (c.set a .consumed) k w ↔ k ≠ a ∧ Owner c k w := by
    simp [Owner.set_iff]
  have holds {k l} (hl : Held (c.set a .consumed) k l) : Held c k l :=
    ((Held.set_iff _).mp hl).resolve_left (by simp [Binding.loan]) |>.2
  refine ⟨?_, ?_, ?_, ?_, ?_, fun hx hy => h.compatible (holds hx) (holds hy),
    h.distinct.set _ _⟩
  · intro r d live
    simp only [update] at live
    split at live
    · contradiction
    · exact h.fresh live
  · intro k w own
    obtain ⟨ne, old⟩ := owners.mp own
    simpa [Bounded, update, gone old ne] using h.bounds old
  · intro r d i live hi
    simp only [update] at live
    split at live
    · contradiction
    next ne =>
      obtain ⟨k, w, old, hit⟩ := h.cover live hi
      refine ⟨k, w, owners.mpr ⟨?_, old⟩, hit⟩
      rintro rfl
      exact ne (hit.1.symm.trans (congrArg Slice.region (old.determined whole)))
  · rintro r i j k ⟨u, hu, hit⟩ ⟨w, hw, hit'⟩
    exact h.unique ⟨u, (owners.mp hu).2, hit⟩ ⟨w, (owners.mp hw).2, hit'⟩
  · intro k l hl
    obtain ⟨j, w, own, sub⟩ := h.backed (holds hl)
    refine ⟨j, w, owners.mpr ⟨?_, own⟩, sub⟩
    rintro rfl
    exact free_name ok (holds hl) (own.determined whole ▸ sub)

end LLVOS.Ownership
