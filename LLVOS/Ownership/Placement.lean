module

public import LLVOS.Ownership.Basic
public import LLVOS.Window.Layout

@[expose] public section

/-! Transport the logical invariant through the CPU sharding function.
    A (rank, offset) pair is always scoped to one allocation ID. -/

namespace LLVOS.Ownership
open FinSystem Verify Storage

variable {S : FinSystem} {n : Nat} {c : Context} {m : Heap}
  {r i : Nat} {d : Nat × Bool} {a : Address} {v : Slice}

def CoversCell (φ : Hom S (flat n)) (v : Slice) (r : Nat) (a : Address) : Prop :=
  v.region = r ∧ a ∈ cells (parts φ v)

def OwnsCell (φ : Hom S (flat n)) (c : Context) (name : String) (r : Nat) (a : Address) : Prop :=
  ∃ v, Owner c name v ∧ CoversCell φ v r a

variable {φ : Hom S (flat n)}

theorem covers_cell_iff :
    CoversCell φ v r a ↔ ∃ i, Hits v r i ∧ (cells (shards φ v.total))[i]? = some a := by
  rw [CoversCell, parts_cells, List.mem_iff_getElem?]
  constructor
  · rintro ⟨region, j, loc⟩
    rw [List.getElem?_take, List.getElem?_drop] at loc
    split at loc <;> try contradiction
    next small => exact ⟨v.first + j, ⟨region, Nat.le_add_right .., Nat.add_lt_add_left small _⟩, loc⟩
  · rintro ⟨i, ⟨region, start, stop⟩, loc⟩
    refine ⟨region, i - v.first, ?_⟩
    have small : i - v.first < v.count := by unfold Slice.stop at stop; omega
    rw [List.getElem?_take_of_lt small, List.getElem?_drop, Nat.add_sub_of_le start, loc]

/-- At the actual packed address, slice membership is equivalent to the
    logical predicate. Injectivity is for cells, even on a shared rank. -/
theorem Bounded.cell_iff (h : Bounded m v) (live : m r = some d)
    (loc : (cells (shards φ d.1))[i]? = some a) :
    CoversCell φ v r a ↔ Hits v r i := by
  have total (region : v.region = r) : v.total = d.1 := by
    have eq := h.1
    rw [region, live] at eq
    exact (congrArg Prod.fst (Option.some.inj eq)).symm
  rw [covers_cell_iff]
  constructor
  · rintro ⟨j, hit, other⟩
    rw [total hit.1] at other
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp loc
    cases (shards_nodup φ d.1).eq_of_getElem?_eq hi (loc.trans other.symm)
    exact hit
  · intro hit
    exact ⟨i, hit, by rw [total hit.1, loc]⟩

theorem Safe.cell_owner (h : Safe c m) (nonempty : 0 < (S.nodes.list ()).length)
    (live : m r = some d) (mem : a ∈ cells (shards φ d.1)) :
    ∃ name, OwnsCell φ c name r a ∧ ∀ other, OwnsCell φ c other r a → other = name := by
  obtain ⟨i, loc⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp loc
  rw [shards_length φ d.1 nonempty] at bound
  have same (name) : OwnsCell φ c name r a ↔ Owns c name r i := by
    constructor <;> rintro ⟨v, own, hit⟩
    · exact ⟨v, own, ((h.bounds own).cell_iff live loc).mp hit⟩
    · exact ⟨v, own, ((h.bounds own).cell_iff live loc).mpr hit⟩
  simp only [same]
  exact h.exactly_one live bound

theorem Safe.placed (h : Safe c m) (φ : Hom S (flat n))
    (nonempty : 0 < (S.nodes.list ()).length) (live : m r = some d) (hi : i < d.1) :
    ∃ a : Address, (cells (shards φ d.1))[i]? = some a ∧ a.1 < n ∧
      a.2 < Memory.capacity ((shards φ d.1).filter (·.device == a.1)) / 8 ∧
      ∃ name, OwnsCell φ c name r a ∧ ∀ other, OwnsCell φ c other r a → other = name := by
  have bound : i < (cells (shards φ d.1)).length := by rw [shards_length φ d.1 nonempty]; exact hi
  have mem := List.getElem_mem bound
  obtain ⟨rank, offset⟩ := address_bounds φ d.1 mem
  exact ⟨_, List.getElem?_eq_getElem bound, rank, offset, h.cell_owner nonempty live mem⟩

theorem Bounded.common_word {x y : Slice} (hx : Bounded m x) (hy : Bounded m y)
    (left : CoversCell φ x r a) (right : CoversCell φ y r a) :
    ∃ i, Hits x r i ∧ Hits y r i := by
  obtain ⟨i, hit, loc⟩ := covers_cell_iff.mp left
  have live := hx.1
  rw [hit.1] at live
  exact ⟨i, hit, (hy.cell_iff live loc).mp right⟩

theorem Safe.cell_overlap (h : Safe c m) {first second : String} {x y : Loan}
    (hx : Held c first x) (hy : Held c second y) (diff : first ≠ second)
    (left : CoversCell φ x.view r a) (right : CoversCell φ y.view r a) :
    (x.right = .read ∧ y.right = .read) ∨
      ∃ g, x.right = .accumulate g ∧ y.right = .accumulate g := by
  obtain ⟨_, u, v⟩ := (h.loan_bounds hx).common_word (h.loan_bounds hy) left right
  exact h.overlap hx hy diff u v

end LLVOS.Ownership
