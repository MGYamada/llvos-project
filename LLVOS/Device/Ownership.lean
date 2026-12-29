module

public import LLVOS.Ownership
public import LLVOS.Device.Contract
public import LLVOS.Storage

@[expose] public section

/-! Refinement of a live loan. Only the leaves may perform memory accesses.
    A partition is a proof about addresses, not an atomic tile store.
    No assumption about the progress or honesty of the native runtime. -/

namespace LLVOS.Device
open Verify Ownership

structure Child (parent child : Loan) : Prop where
  within : Within child.view parent.view
  mode : child.right = parent.right

variable {p q a b x y : Loan} {xs ys : List Loan}

theorem Child.trans (left : Child p a) (right : Child a x) : Child p x := by
  obtain ⟨⟨r, t, s, l, u, _⟩, m⟩ := left
  obtain ⟨⟨r', t', s', l', u', h⟩, m'⟩ := right
  exact ⟨⟨r'.trans r, t'.trans t, s'.trans s, Nat.le_trans l l', Nat.le_trans u' u, h⟩, m'.trans m⟩

theorem Child.byte {r i} (sub : Child p x) (hit : CoversByte x.view r i) :
    CoversByte p.view r i := by
  obtain ⟨⟨region, _, _, lo, hi, _⟩, _⟩ := sub
  obtain ⟨same, start, stop⟩ := covers_byte_iff.mp hit
  exact covers_byte_iff.mpr ⟨region.symm.trans same, Nat.le_trans lo start, Nat.lt_of_lt_of_le stop hi⟩

theorem Child.unrelated (sub : Child p x) (ok : p.compatible q = true) : x.compatible q = true := by
  obtain ⟨⟨r, _, _, lo, hi, _⟩, mode⟩ := sub
  simp only [Loan.compatible, r, mode, Bool.or_eq_true, decide_eq_true_eq] at *
  rcases ok with ((same | left) | right) | compatible
  · exact .inl (.inl (.inl same))
  · exact .inl (.inl (.inr (Nat.le_trans hi left)))
  · exact .inl (.inr (Nat.le_trans right lo))
  · exact .inr compatible

theorem Child.compatible (left : Child a x) (right : Child b y)
    (ok : a.compatible b = true) : x.compatible y = true := by
  rw [compatible_comm]
  exact right.unrelated (by rw [compatible_comm]; exact left.unrelated ok)

/-- Any nesting of sharding, sub-views and lanes. Empty shards have no
    accesses. Internal nodes are suspended until the corresponding join. -/
inductive Frontier : Loan → List Loan → Prop where
  | idle (p : Loan) : Frontier p []
  | leaf {p x : Loan} (sub : Child p x) : Frontier p [x]
  | fork {p a b : Loan} {xs ys : List Loan} (left : Child p a) (right : Child p b) (ok : a.compatible b = true)
      (f : Frontier a xs) (g : Frontier b ys) : Frontier p (xs ++ ys)

theorem Frontier.sub (f : Frontier p xs) (mem : x ∈ xs) : Child p x := by
  induction f with
  | idle => contradiction
  | leaf h => simp only [List.mem_singleton] at mem; subst x; exact h
  | fork left right _ _ _ hl hr =>
    rcases List.mem_append.mp mem with a | b
    · exact left.trans (hl a)
    · exact right.trans (hr b)

theorem Frontier.pairwise (f : Frontier p xs) :
    xs.Pairwise (fun a b => a.compatible b = true) := by
  induction f with
  | idle | leaf => simp
  | fork _ _ ok left right hl hr =>
    exact List.pairwise_append.mpr ⟨hl, hr, fun _ a _ b => (left.sub a).compatible (right.sub b) ok⟩

theorem Frontier.cross (left : Frontier p xs) (right : Frontier q ys) (ok : p.compatible q = true)
    (hx : x ∈ xs) (hy : y ∈ ys) : x.compatible y = true :=
  (left.sub hx).compatible (right.sub hy) ok

/-- In particular, an unrelated source loan need not be withdrawn when
    children run. An exclusive parent cannot act while a child is live. -/
theorem Frontier.suspend (f : Frontier p xs) (mem : x ∈ xs) (write : p.right = .write) :
    p.compatible x = false := by
  obtain ⟨⟨region, _, _, lo, hi, pos⟩, _⟩ := f.sub mem
  have e : p = ⟨p.view, .write⟩ := by rw [← write]
  have start := within_start (f.sub mem).within
  have overlaps : p.view.first < x.view.stop := by unfold Slice.stop; omega
  rw [show p.compatible x = (Loan.mk p.view .write).compatible x from congrArg (·.compatible x) e]
  exact Loan.task_blocks_window p.view x region.symm overlaps start.2.2

/-- For a byte reached through any number of subdivisions, the verifier's
    original source owner is still unique. -/
theorem Frontier.owner {c m name r byte} (f : Frontier p xs) (mem : x ∈ xs)
    (safe : Safe c m) (held : Held c name p) (hit : CoversByte x.view r byte) :
    ∃ k, OwnsByte c k r byte ∧ ∀ j, OwnsByte c j r byte → j = k := by
  obtain ⟨region, _, bound⟩ := covers_byte_iff.mp ((f.sub mem).byte hit)
  obtain ⟨live, _, hi⟩ := safe.loan_bounds held
  rw [region] at live
  exact safe.byte_owner live (show byte < 8 * p.view.total by omega)

/-- While an event is outstanding only its children are active. After
    the successful join the exact original loan returns once. -/
def availableLoans (parent : Loan) (children : List Loan) : Option Stamp → List Loan
  | some _ => children
  | none => [parent]

theorem restored {pending next : Option Stamp} {r : Receipt} (ok : join pending r = .ok next)
    (parent : Loan) (children : List Loan) :
    availableLoans parent children pending = children ∧
    availableLoans parent children next = [parent] ∧
    ∀ r', join next r' = .error "duplicate device completion" := by
  obtain ⟨before, _, _, _, _, after⟩ := join_iff.mp ok
  exact ⟨by rw [before]; rfl, by rw [after]; rfl, join_once ok⟩

open Storage FinSystem

/-- Proof-only expansion of the rows used by both CPU and device plans,
    pairing a packed address with an absolute logical index. -/
def expand (s : Span) : List (Address × Nat) :=
  ((List.range' s.start s.count).map (s.rank, ·)).zipIdx s.first

theorem expand_spans {S : FinSystem} (ss : List (Memory.Shard S)) (i first : Nat) :
    (spans ss i first).flatMap expand = (cells ss).zipIdx first := by
  induction ss generalizing i first with
  | nil => simp [spans]
  | cons s ss ih =>
    rw [spans, List.flatMap_cons, cells_cons, List.zipIdx_append]
    simp only [expand, addresses, List.length_map, List.length_range', ih]

theorem expand_parts {S : FinSystem} {n} (φ : Hom S (.flat n)) (v : Slice) (i : Nat)
    (bound : i < v.count) :
    ((spans (parts φ v) 0 v.first).flatMap expand)[i]? =
      (cells (shards φ v.total))[v.first + i]?.map (·, v.first + i) := by
  rw [expand_spans, parts_cells, List.getElem?_zipIdx, List.getElem?_take_of_lt bound,
    List.getElem?_drop]

/-- Offset into the logical region, independent of packing on the rank. -/
def Lane.index (t : Lane) (v : Slice) := v.first + t.offset

def Lane.loan (t : Lane) (p : Loan) : Loan :=
  ⟨{ p.view with first := t.index p.view, count := 1 }, p.right⟩

theorem Lane.child {t : Lane} (h : t.active p.view.count) : Child p (t.loan p) := by
  refine ⟨⟨rfl, rfl, rfl, Nat.le_add_right .., ?_, Nat.zero_lt_one⟩, rfl⟩
  have := h.2.2
  simp only [loan, index, Slice.stop]
  omega

theorem Lane.unique {t u : Lane} {n : Nat} (h : t.active n) (k : u.active n)
    (same : t.offset = u.offset) : t = u := by
  obtain ⟨_, ht, _⟩ := h
  obtain ⟨_, hu, _⟩ := k
  cases t; cases u
  simp only [offset, width, Lane.mk.injEq] at *
  omega

/-- The actual ceil-div grid covers every word exactly once, including a
    partial last group and a nonzero starting offset. -/
theorem Lane.exact {v : Slice} {i} (start : v.first ≤ i) (bound : i < v.stop) :
    ∃ t : Lane, t.active v.count ∧ t.index v = i ∧
      ∀ u : Lane, u.active v.count → u.index v = i → u = t := by
  let t : Lane := ⟨(i - v.first) / width, (i - v.first) % width⟩
  have h : t.active v.count := by
    simp only [t, active, groups, offset, width, Slice.stop] at *
    omega
  have idx : t.index v = i := by simp only [t, index, offset, width]; omega
  refine ⟨t, h, idx, fun u k same => unique k h ?_⟩
  exact Nat.add_left_cancel (same.trans idx.symm)

theorem Lane.empty (t : Lane) : ¬ t.active 0 := by simp [active]

theorem Lane.packed {t : Lane} {s : Span} (h : t.active s.count) :
    (expand s)[t.offset]? = some ((s.rank, s.start + t.offset), s.first + t.offset) := by
  simp [expand, h.2.2]

/-- Width matters. Distinct lanes never touch a common byte, even when
    the queried address is unaligned. -/
theorem Lane.disjoint {t u : Lane} (h : t.active p.view.count) (k : u.active p.view.count)
    (different : t ≠ u) :
    (t.loan p).view.bytes.stop ≤ (u.loan p).view.bytes.start ∨
    (u.loan p).view.bytes.stop ≤ (t.loan p).view.bytes.start := by
  have ne : t.offset ≠ u.offset := fun e => different (unique h k e)
  simp only [loan, index, Slice.bytes, Memory.Range.stop]
  omega

theorem Lane.compatible {t u : Lane} (h : t.active p.view.count) (k : u.active p.view.count)
    (different : t ≠ u) : (t.loan p).compatible (u.loan p) = true := by
  have ne : t.offset ≠ u.offset := fun e => different (unique h k e)
  rcases Nat.lt_or_gt_of_ne ne with before | after
  · apply Loan.disjoint_compatible
    simp only [loan, index, Slice.stop]
    omega
  · rw [compatible_comm]
    apply Loan.disjoint_compatible
    simp only [loan, index, Slice.stop]
    omega

/-- Relate an active lane to the very address list used to pack a Window.
    The name is unique even when multiple logical shards share a rank. -/
theorem Lane.placed {S : FinSystem} {n : Nat} (φ : FinSystem.Hom S (.flat n))
    (nonempty : 0 < (S.nodes.list ()).length) {c m name t}
    (safe : Safe c m) (held : Held c name p) (active : Lane.active t p.view.count) :
    ∃ addr, (Storage.cells (Storage.shards φ p.view.total))[t.index p.view]? = some addr ∧
      CoversCell φ (t.loan p).view p.view.region addr ∧
      ∃ k, OwnsCell φ c k p.view.region addr ∧ ∀ j, OwnsCell φ c j p.view.region addr → j = k := by
  obtain ⟨live, _, hi⟩ := safe.loan_bounds held
  have bound : t.index p.view < p.view.total := by
    have := active.2.2
    unfold index
    unfold Slice.stop at hi
    omega
  obtain ⟨addr, loc, _, _, owner⟩ := safe.placed φ nonempty live bound
  refine ⟨addr, loc, covers_cell_iff.mpr ⟨_, ?_, loc⟩, owner⟩
  exact ⟨rfl, Nat.le_refl _, Nat.lt_add_one _⟩

end LLVOS.Device
