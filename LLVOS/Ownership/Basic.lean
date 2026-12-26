module

public import LLVOS.Verify

@[expose] public section

/-! Source names are looked up in the actual verifier. Live allocations are
    computed independently, by replaying just alloc/free in the numeric code.
    All intervals are half-open and measured in i64 words. -/

namespace LLVOS.Ownership
open Verify

abbrev Heap := Nat → Option (Nat × Bool)

def empty : Heap := fun _ => none

def update (m : Heap) : Op → Heap
  | .memory (.alloc v) => fun r => if r = v.region then some (v.total, v.shared) else m r
  | .memory (.free id) => fun r => if r = id then none else m r
  | _ => m

def heap (s : State) : Heap := s.code.toList.foldl update empty

def Owner (c : Context) (name : String) (v : Slice) : Prop :=
  c.env.lookup name = some (.view v)

def Held (c : Context) (name : String) (l : Loan) : Prop :=
  (c.env.lookup name).bind Binding.loan = some l

def Hits (v : Slice) (r i : Nat) : Prop :=
  v.region = r ∧ v.first ≤ i ∧ i < v.stop

def Owns (c : Context) (name : String) (r i : Nat) : Prop :=
  ∃ v, Owner c name v ∧ Hits v r i

def Bounded (m : Heap) (v : Slice) : Prop :=
  m v.region = some (v.total, v.shared) ∧ 0 < v.count ∧ v.stop ≤ v.total

/-- Lookups see every binding in the verifier's association list. -/
def Distinct (c : Context) : Prop := (c.env.map Prod.fst).Nodup

theorem Distinct.set {c} (h : Distinct c) (k : String) (b : Binding) : Distinct (c.set k b) := by
  have keys : (c.set k b).env.map Prod.fst = k :: (c.env.map Prod.fst).erase k := by
    rw [List.erase_eq_eraseP', List.eraseP_map]
    rfl
  unfold Distinct at *
  rw [keys, List.nodup_cons]
  exact ⟨h.not_mem_erase, h.erase _⟩

theorem Distinct.lookup {c a b} (h : Distinct c) (mem : (a, b) ∈ c.env) :
    c.env.lookup a = some b := by
  unfold Distinct at h
  generalize c.env = entries at h mem ⊢
  induction entries with
  | nil => contradiction
  | cons p xs ih =>
    obtain ⟨k, val⟩ := p
    obtain ⟨ne, nodup⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp mem with same | more
    · cases same; simp
    · have diff : a ≠ k := by
        rintro rfl
        exact ne (List.mem_map.mpr ⟨_, more, rfl⟩)
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr diff, ih nodup more]

/-- No element enumeration. Coverage and uniqueness concern every word of
    each live allocation, independently of the number of names in scope. -/
structure Safe (c : Context) (m : Heap) : Prop where
  fresh : ∀ {r d}, m r = some d → r < c.next
  bounds : ∀ {a v}, Owner c a v → Bounded m v
  cover : ∀ {r d i}, m r = some d → i < d.1 → ∃ a, Owns c a r i
  unique : ∀ {r i a b}, Owns c a r i → Owns c b r i → a = b
  backed : ∀ {a l}, Held c a l → ∃ b v, Owner c b v ∧ Within l.view v
  compatible : ∀ {a b x y}, Held c a x → Held c b y → a ≠ b → x.compatible y = true
  distinct : Distinct c

variable {c t : Context} {m : Heap} {a b : String} {v w : Slice}
  {x y : Loan} {r i : Nat}

theorem Safe.exactly_one (h : Safe c m) {d} (live : m r = some d) (hi : i < d.1) :
    ∃ a, Owns c a r i ∧ ∀ b, Owns c b r i → b = a := by
  obtain ⟨a, ha⟩ := h.cover live hi
  exact ⟨a, ha, fun _ hb => h.unique hb ha⟩

theorem Safe.live (h : Safe c m) (own : Owns c a r i) :
    ∃ d, m r = some d ∧ i < d.1 := by
  obtain ⟨v, hv, rfl, _, hi⟩ := own
  obtain ⟨live, _, end_⟩ := h.bounds hv
  exact ⟨_, live, Nat.lt_of_lt_of_le hi end_⟩

theorem Safe.loan_bounds (h : Safe c m) (l : Held c a x) : Bounded m x.view := by
  obtain ⟨_, _, hv, hr, ht, hs, _, hend, hn⟩ := h.backed l
  obtain ⟨live, _, bound⟩ := h.bounds hv
  exact ⟨by rw [hr, ht, hs, live], hn, ht.symm ▸ Nat.le_trans hend bound⟩

theorem Safe.overlap (h : Safe c m) (left : Held c a x) (right : Held c b y)
    (different : a ≠ b) (hx : Hits x.view r i) (hy : Hits y.view r i) :
    (x.right = .read ∧ y.right = .read) ∨
      ∃ g, x.right = .accumulate g ∧ y.right = .accumulate g :=
  x.overlap_compatible y (h.compatible left right different)
    (hx.1.trans hy.1.symm) (Nat.lt_of_le_of_lt hx.2.1 hy.2.2)
    (Nat.lt_of_le_of_lt hy.2.1 hx.2.2)

theorem Safe.exclusive (h : Safe c m) (left : Held c a x) (right : Held c b y)
    (write : x.right = .write) (hx : Hits x.view r i) (hy : Hits y.view r i) : a = b := by
  by_cases e : a = b
  · exact e
  · have := h.overlap left right e hx hy
    simp [write] at this

theorem compatible_comm (x y : Loan) : x.compatible y = y.compatible x := by
  simp only [Loan.compatible, CoTangent.Borrow.symmetric x.right y.right]
  by_cases e : x.view.region = y.view.region
  · simp [e, Bool.or_comm (decide (x.view.stop ≤ y.view.first))]
  · simp [bne_iff_ne.mpr e, bne_iff_ne.mpr (Ne.symm e)]

theorem lookup_mem {k : String} {e : List (String × Binding)} {b}
    (h : e.lookup k = some b) : (k, b) ∈ e := by
  obtain ⟨l, r, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem available (ok : c.available x = .ok ()) (l : Held c a y) :
    x.compatible y = true := by
  obtain ⟨b, found, loan⟩ := Option.bind_eq_some_iff.mp l
  cases h : c.env.find? (conflicts x) with
  | none =>
    have := (List.find?_eq_none.mp h) (a, b) (lookup_mem found)
    simpa [conflicts, loan] using this
  | some p =>
    obtain ⟨key, b⟩ := p
    unfold Context.available at ok
    rw [h] at ok
    cases b <;> contradiction

theorem Safe.available_iff (h : Safe c m) (x : Loan) :
    c.available x = .ok () ↔ ∀ a y, Held c a y → x.compatible y = true := by
  refine ⟨fun ok _ _ held => available ok held, ?_⟩
  intro fits
  have no : c.env.find? (conflicts x) = none := by
    apply List.find?_eq_none.mpr
    rintro ⟨a, b⟩ mem
    cases l : b.loan with
    | none => simp [conflicts, l]
    | some y =>
      have held : Held c a y := by simp [Held, h.distinct.lookup mem, l]
      simp [conflicts, l, fits a y held]
  simp [Context.available, no]
  rfl

theorem available_write (ok : c.available ⟨v, .write⟩ = .ok ()) (l : Held c a y)
    (hv : Hits v r i) (hy : Hits y.view r i) : False := by
  have no := Loan.task_blocks_window v y (hv.1.trans hy.1.symm)
    (Nat.lt_of_le_of_lt hv.2.1 hy.2.2) (Nat.lt_of_le_of_lt hy.2.1 hv.2.2)
  exact Bool.noConfusion ((available ok l).symm.trans no)

theorem lookup_set (c : Context) (a : String) (x : Binding) (b : String) :
    (c.set a x).env.lookup b = if b = a then some x else c.env.lookup b := by
  by_cases e : b = a
  · simp [e, Context.set]
  simp only [Context.set, List.lookup_cons, beq_eq_false_iff_ne.mpr e, ite_eq_right e]
  induction c.env with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨name, val⟩ := pair
    by_cases eq : name = a
    · simp [eq, List.lookup_cons, beq_eq_false_iff_ne.mpr e]
    · simp [eq, List.lookup_cons, ih]

theorem Owner.set_iff (x : Binding) :
    Owner (c.set a x) b v ↔ (b = a ∧ x = .view v) ∨ (b ≠ a ∧ Owner c b v) := by
  unfold Owner
  rw [lookup_set]
  split <;> simp_all

theorem Held.set_iff (val : Binding) :
    Held (c.set a val) b x ↔ (b = a ∧ val.loan = some x) ∨ (b ≠ a ∧ Held c b x) := by
  unfold Held
  rw [lookup_set]
  split <;> simp_all

theorem Owner.no_loan (has : Owner c a v) (l : Held c a x) : False := by
  simp [Held, show c.env.lookup a = _ from has, Binding.loan] at l

theorem Owner.determined (one : Owner c a v) (two : Owner c a w) : v = w :=
  Binding.view.inj (Option.some.inj (Eq.trans (Eq.symm one) two))

theorem within_start (sub : Within v w) : Hits w v.region v.first :=
  ⟨sub.1.symm, sub.2.2.2.1, Nat.lt_of_lt_of_le
    (by unfold Slice.stop; have := sub.2.2.2.2.2; omega) sub.2.2.2.2.1⟩

theorem within_self (h : Safe c m) (own : Owner c a v) : Within v v :=
  ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, (h.bounds own).2.1⟩

/-- A partition or release cannot consume a name backing any live loan. -/
theorem free_name (ok : c.available ⟨v, .write⟩ = .ok ())
    (l : Held c a y) (sub : Within y.view v) : False :=
  available_write ok l (within_start sub)
    ⟨rfl, Nat.le_refl _, by unfold Slice.stop; have := sub.2.2.2.2.2; omega⟩

end LLVOS.Ownership
