module

public import LLVOS.Ownership.Basic

public section

namespace LLVOS.Ownership
open Verify

variable {c t : Context} {m : Heap} {a b src dst : String} {x y v : Slice}

private theorem Safe.reindex (h : Safe c m) (rename : Nat → String → String)
    (next : t.next = c.next) (distinct : Distinct t)
    (bounds : ∀ {k w}, Owner t k w → Bounded m w)
    (forward : ∀ {r i k}, Owns c k r i → Owns t (rename i k) r i)
    (back : ∀ {r i k}, Owns t k r i → ∃ j, Owns c j r i ∧ rename i j = k)
    (loans : ∀ {k l}, Held t k l → Held c k l)
    (unchanged : ∀ {k l j w}, Held c k l → Owner c j w → Within l.view w → Owner t j w) :
    Safe t m := by
  refine ⟨fun live => next.symm ▸ h.fresh live, bounds, ?_, ?_, ?_,
    fun l l' => h.compatible (loans l) (loans l'), distinct⟩
  · intro r d i live hi
    obtain ⟨k, old⟩ := h.cover live hi
    exact ⟨_, forward old⟩
  · intro r i u v left right
    obtain ⟨j, hj, rfl⟩ := back left
    obtain ⟨k, hk, rfl⟩ := back right
    rw [h.unique hj hk]
  · intro k l loan
    obtain ⟨j, w, own, sub⟩ := h.backed (loans loan)
    exact ⟨j, w, unchanged (loans loan) own sub, sub⟩

/-- The word at the cut belongs to the right child. All held ranges keep
    their original named owner, including those on sibling slices. -/
theorem Safe.split (h : Safe c m) (has : Owner c src v)
    (ok : c.available ⟨v, .write⟩ = .ok ()) {n : Nat} (cut : 0 < n ∧ n < v.count)
    (left : c.env.lookup a = none) (right : c.env.lookup b = none) (ne : a ≠ b) :
    Safe (((c.set src .consumed).set a (.view {v with count := n})).set b
      (.view {v with first := v.first + n, count := v.count - n})) m := by
  let x := {v with count := n}
  let y := {v with first := v.first + n, count := v.count - n}
  let t := ((c.set src .consumed).set a (.view x)).set b (.view y)
  have shape {k w} : Owner t k w ↔ (k = b ∧ w = y) ∨ (k = a ∧ w = x) ∨
      (k ≠ src ∧ Owner c k w) := by
    have na (h : Owner c k w) : k ≠ a := by
      rintro rfl
      simp [Owner, left] at h
    have nb (h : Owner c k w) : k ≠ b := by
      rintro rfl
      simp [Owner, right] at h
    simp only [t, Owner.set_iff, Binding.view.injEq, reduceCtorEq]
    grind
  have stay {k w} (own : Owner c k w) (e : k ≠ src) : Owner t k w :=
    shape.mpr (.inr (.inr ⟨e, own⟩))
  obtain ⟨live, _, bound⟩ := h.bounds has
  let rename := fun i k => if k = src then if i < v.first + n then a else b else k
  apply h.reindex (t := t) rename rfl (((h.distinct.set _ _).set _ _).set _ _)
  · intro k w hw
    rcases shape.mp hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, old⟩
    · refine ⟨live, ?_, ?_⟩ <;> simp only [y, Slice.stop] at * <;> omega
    · exact ⟨live, cut.1, by simp only [x, Slice.stop] at *; omega⟩
    · exact h.bounds old
  · rintro r i k ⟨w, hw, hit⟩
    by_cases e : k = src
    · subst k
      obtain rfl := has.determined hw
      by_cases side : i < v.first + n
      · exact ⟨x, shape.mpr (.inr (.inl ⟨by simp [rename, side], rfl⟩)), hit.1, hit.2.1, side⟩
      · refine ⟨y, shape.mpr (.inl ⟨by simp [rename, side], rfl⟩), hit.1, ?_, ?_⟩ <;>
          simp only [y, Hits, Slice.stop] at * <;> omega
    · exact ⟨w, by simpa [rename, e] using stay hw e, hit⟩
  · rintro r i k ⟨w, hw, hit⟩
    rcases shape.mp hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e, old⟩
    · have side : ¬i < v.first + n := Nat.not_lt.mpr hit.2.1
      exact ⟨src, ⟨v, has, hit.1, by simp only [Hits, y, Slice.stop] at *; omega,
        by simp only [Hits, y, Slice.stop] at *; omega⟩, by simp [rename, side]⟩
    · have side : i < v.first + n := hit.2.2
      exact ⟨src, ⟨v, has, hit.1, hit.2.1, by simp only [Slice.stop]; omega⟩,
        by simp [rename, side]⟩
    · exact ⟨k, ⟨w, old, hit⟩, by simp [rename, e]⟩
  · intro k l hl
    simp only [t, Held.set_iff, Binding.loan, reduceCtorEq, and_false, false_or] at hl
    exact hl.2.2.2
  · intro k l j w hl hw sub
    apply stay hw
    rintro rfl
    exact free_name ok hl (hw.determined has ▸ sub)

private theorem within_trans {u : Slice} (p : Within u x) (q : Within x y) : Within u y :=
  ⟨p.1.trans q.1, p.2.1.trans q.2.1, p.2.2.1.trans q.2.2.1,
    Nat.le_trans q.2.2.2.1 p.2.2.2.1, Nat.le_trans p.2.2.2.2.1 q.2.2.2.2.1, p.2.2.2.2.2⟩

/-- Merge permits any two ordered adjacent owners of the same region.
    In particular they need not have originated in a single split. -/
theorem Safe.merge (h : Safe c m) (left : Owner c a x) (right : Owner c b y)
    (same : x.region = y.region) (adj : x.stop = y.first)
    (ok : c.available ⟨{ x with count := x.count + y.count }, .write⟩ = .ok ())
    (unused : c.env.lookup dst = none) :
    Safe (((c.set a .consumed).set b .consumed).set dst
      (.view {x with count := x.count + y.count})) m := by
  let z := {x with count := x.count + y.count}
  let t := ((c.set a .consumed).set b .consumed).set dst (.view z)
  obtain ⟨lx, nx, _⟩ := h.bounds left
  obtain ⟨ly, ny, ey⟩ := h.bounds right
  have matching := Prod.mk.inj (Option.some.inj (lx.symm.trans ((congrArg m same).trans ly)))
  have last : z.stop = y.stop := by simp [z, Slice.stop, ← adj, Nat.add_assoc]
  have xz : Within x z := ⟨rfl, rfl, rfl, Nat.le_refl _, by rw [last, adj]; simp [Slice.stop], nx⟩
  have yz : Within y z := ⟨same.symm, matching.1.symm, matching.2.symm,
    by rw [← adj]; simp [z, Slice.stop], Nat.le_of_eq last.symm, ny⟩
  have shape {k w} : Owner t k w ↔ (k = dst ∧ w = z) ∨ (k ≠ a ∧ k ≠ b ∧ Owner c k w) := by
    have nd (old : Owner c k w) : k ≠ dst := by
      rintro rfl
      simp [Owner, unused] at old
    simp only [t, Owner.set_iff, Binding.view.injEq, reduceCtorEq]
    grind
  let rename := fun (_ : Nat) k => if k = a ∨ k = b then dst else k
  apply h.reindex (t := t) rename rfl (((h.distinct.set _ _).set _ _).set _ _)
  · intro k w hw
    rcases shape.mp hw with ⟨_, rfl⟩ | ⟨_, _, old⟩
    · exact ⟨lx, by simp only [z]; omega, by rw [last]; exact Nat.le_trans ey (Nat.le_of_eq matching.1.symm)⟩
    · exact h.bounds old
  · rintro r i k ⟨w, hw, hit⟩
    by_cases changed : k = a ∨ k = b
    · refine ⟨z, shape.mpr (.inl ⟨by simp [rename, changed], rfl⟩), ?_⟩
      rcases changed with rfl | rfl
      · have e := hw.determined left
        rw [e] at hit
        exact ⟨hit.1, hit.2.1, Nat.lt_of_lt_of_le hit.2.2 xz.2.2.2.2.1⟩
      · have e := hw.determined right
        rw [e] at hit
        exact ⟨same.trans hit.1, Nat.le_trans yz.2.2.2.1 hit.2.1, last.symm ▸ hit.2.2⟩
    · rw [show rename i k = k by simp [rename, changed]]
      exact ⟨w, shape.mpr (.inr ⟨fun e => changed (.inl e), fun e => changed (.inr e), hw⟩), hit⟩
  · rintro r i k ⟨w, hw, hit⟩
    rcases shape.mp hw with ⟨rfl, rfl⟩ | ⟨ha, hb, old⟩
    · by_cases side : i < x.stop
      · exact ⟨a, ⟨x, left, hit.1, hit.2.1, side⟩, by simp [rename]⟩
      · exact ⟨b, ⟨y, right, same.symm.trans hit.1,
          adj ▸ (Nat.le_of_not_lt side), last ▸ hit.2.2⟩, by simp [rename]⟩
    · exact ⟨k, ⟨w, old, hit⟩, by simp [rename, ha, hb]⟩
  · intro k l hl
    simp only [t, Held.set_iff, Binding.loan, reduceCtorEq, and_false, false_or] at hl
    exact hl.2.2.2
  · intro k l j w hl hw sub
    apply shape.mpr
    refine .inr ⟨?_, ?_, hw⟩
    · rintro rfl
      exact free_name ok hl (within_trans (hw.determined left ▸ sub) xz)
    · rintro rfl
      exact free_name ok hl (within_trans (hw.determined right ▸ sub) yz)

end LLVOS.Ownership
