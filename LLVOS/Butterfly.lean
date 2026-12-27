module

@[expose] public section

/-! Low-bit-first reduction of a field in logical PID order.  Each level
    pairs adjacent surviving nodes. A lone left child is carried verbatim.
    No algebraic law on the binary operation is required. -/

namespace LLVOS.Butterfly

variable {α : Type u}

/-- Number of rounds needed to cover the entire field, including the
    degenerate cases of zero or one participant. -/
def height (n : Nat) : Nat :=
  if n ≤ 1 then 0 else (n - 1).log2 + 1

theorem height_le_iff {n k : Nat} : height n ≤ k ↔ n ≤ 2 ^ k := by
  unfold height
  split
  · have := Nat.pow_pos (n := k) (a := 2) (by decide)
    omega
  · have := Nat.log2_lt (n := n - 1) (k := k) (by omega)
    omega

theorem height_covers (n : Nat) : n ≤ 2 ^ height n :=
  height_le_iff.mp (Nat.le_refl _)

/-- Allocate one compact row. The left member always exists, so no
    inhabitant of the element type or padding value is needed. -/
def round (add : α → α → α) (xs : Array α) : Array α :=
  Array.ofFn fun i : Fin ((xs.size + 1) / 2) =>
    let j := 2 * i.val
    let left := xs[j]'(by have := i.isLt; dsimp [j]; omega)
    if h : j + 1 < xs.size then add left xs[j+1] else left

@[simp] theorem size_round (add : α → α → α) (xs : Array α) :
    (round add xs).size = (xs.size + 1) / 2 := Array.size_ofFn

/-- The reference execution works on successive arrays, without allocating
    a tree or a per-rank routing table. -/
def level (add : α → α → α) (xs : Array α) : Nat → Array α
  | 0 => xs
  | k+1 => round add (level add xs k)

def reduce (add : α → α → α) (xs : Array α) : Option α :=
  (level add xs (height xs.size))[0]?

@[simp] theorem level_zero (add : α → α → α) (xs : Array α) : level add xs 0 = xs := rfl

theorem level_succ (add : α → α → α) (xs : Array α) (k : Nat) :
    level add xs (k+1) = round add (level add xs k) := rfl

theorem reduce_eq_level (add : α → α → α) (xs : Array α) :
    reduce add xs = (level add xs (height xs.size))[0]? := rfl

@[simp] theorem reduce_empty (add : α → α → α) :
    reduce add #[] = none := rfl

@[simp] theorem reduce_singleton (add : α → α → α) (x : α) :
    reduce add #[x] = some x := rfl

/-- An absent subtree represents no inputs. It never causes an addition. -/
def merge (add : α → α → α) : Option α → Option α → Option α
  | none, r => r
  | l, none => l
  | some x, some y => some (add x y)

@[simp] theorem merge_none_right (add : α → α → α) (x : Option α) :
    merge add x none = x := by cases x <;> rfl

@[simp] theorem merge_eq_none (add : α → α → α) (x y : Option α) :
    merge add x y = none ↔ x = none ∧ y = none := by
  cases x <;> cases y <;> simp [merge]

theorem round_get (add : α → α → α) (xs : Array α) (i : Nat) :
    (round add xs)[i]? = merge add xs[2*i]? xs[2*i+1]? := by
  by_cases h : 2*i < xs.size
  · have hi : i < (round add xs).size := by rw [size_round]; omega
    rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem h]
    unfold round at hi ⊢
    rw [Array.getElem_ofFn]
    by_cases hr : 2*i+1 < xs.size
    · simp only [hr, ↓reduceDIte, Array.getElem?_eq_getElem hr, merge]
    · simp only [hr, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_gt hr), merge]
  · rw [Array.getElem?_eq_none (by rw [size_round]; omega),
        Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
    rfl

theorem level_succ_get (add : α → α → α) (xs : Array α) (k i : Nat) :
    (level add xs (k+1))[i]? =
      merge add (level add xs k)[2*i]? (level add xs k)[2*i+1]? :=
  round_get add _ _

/-- A subtree rooted at logical PID `base` after `k` rounds. The argument
    `input` supplies a leaf value or marks a position outside the field. -/
def subtree (add : α → α → α) (input : Nat → Option α) : Nat → Nat → Option α
  | 0, base => input base
  | k+1, base => merge add (subtree add input k base)
      (subtree add input k (base + 2^k))

theorem left_pid (k i : Nat) : 2*i * 2^k = i * 2^(k+1) := by
  rw [Nat.pow_succ, Nat.mul_comm 2 i, Nat.mul_assoc, Nat.mul_comm 2 (2^k)]

theorem right_pid (k i : Nat) : (2*i+1) * 2^k = 2*i * 2^k + 2^k := by
  rw [Nat.add_mul, Nat.one_mul]

theorem stride_mask (k i : Nat) : i * 2^k &&& 2^k = (i%2) * 2^k := by
  simpa only [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_one_is_mod] using
    (Nat.shiftLeft_and_distrib (a := i) (b := 1) (i := k)).symm

/-- The bit test on an active PID selects exactly the aligned survivors
    of the next round, including a tail without a partner. -/
theorem survivor_iff (k p : Nat) (active : 2^k ∣ p) :
    p &&& 2^k = 0 ↔ 2^(k+1) ∣ p := by
  obtain ⟨i, rfl⟩ := active
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  rw [Nat.mul_comm (2^k) i, stride_mask, Nat.mul_eq_zero,
    Nat.mul_comm i (2^k), Nat.pow_succ, Nat.mul_dvd_mul_iff_left pos]
  simp [Nat.dvd_iff_mod_eq_zero]

private theorem even_xor_one (i : Nat) : 2*i ^^^ 1 = 2*i+1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor]
  cases j with
  | zero =>
    simp only [Nat.testBit_zero, Nat.mul_mod_right, Nat.mul_add_mod_self_left]
    rfl
  | succ j =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    rw [show (2*i+1)/2 = 2*i/2 by omega, show 1/2 = (0 : Nat) by decide]
    simp

/-- Partner selection by toggling the k-th low bit agrees with the
    adjacent compact-row pairing used by the interpreter. -/
theorem xor_right (k i : Nat) : 2*i * 2^k ^^^ 2^k = (2*i+1) * 2^k := by
  simpa only [Nat.shiftLeft_eq, Nat.one_mul, even_xor_one] using
    (Nat.shiftLeft_xor_distrib (a := 2*i) (b := 1) (i := k)).symm

theorem xor_left (k i : Nat) : (2*i+1) * 2^k ^^^ 2^k = 2*i * 2^k := by
  rw [← xor_right, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Compact row index `i` is owned by PID `i * 2^k`. -/
theorem level_get (add : α → α → α) (xs : Array α) (k i : Nat) :
    (level add xs k)[i]? = subtree add (fun p => xs[p]?) k (i * 2^k) := by
  induction k generalizing i with
  | zero => simp [level, subtree]
  | succ k ih =>
    rw [level, round_get, ih, ih, subtree, right_pid, left_pid]

theorem subtree_eq_none (add : α → α → α) (xs : Array α) (k base : Nat) :
    subtree add (fun p => xs[p]?) k base = none ↔ xs.size ≤ base := by
  induction k generalizing base with
  | zero => exact Array.getElem?_eq_none_iff
  | succ k ih =>
    rw [subtree, merge_eq_none, ih, ih]
    exact ⟨And.left, fun h => ⟨h, Nat.le_trans h (Nat.le_add_right _ _)⟩⟩

theorem level_has_index (add : α → α → α) (xs : Array α) (k i : Nat) :
    i < (level add xs k).size ↔ i * 2^k < xs.size := by
  rw [← Nat.not_le, ← Array.getElem?_eq_none_iff, level_get, subtree_eq_none, Nat.not_le]

theorem reduce_eq_subtree (add : α → α → α) (xs : Array α) :
    reduce add xs = subtree add (fun p => xs[p]?) (height xs.size) 0 := by
  rw [reduce, level_get, Nat.zero_mul]

@[simp] theorem reduce_eq_none (add : α → α → α) (xs : Array α) :
    reduce add xs = none ↔ xs.size = 0 := by
  rw [reduce_eq_subtree, subtree_eq_none, Nat.le_zero]

theorem final_size (add : α → α → α) (xs : Array α) :
    (level add xs (height xs.size)).size = if xs.size = 0 then 0 else 1 := by
  have first := level_has_index add xs (height xs.size) 0
  have second := level_has_index add xs (height xs.size) 1
  rw [Nat.zero_mul] at first
  rw [Nat.one_mul] at second
  have last := height_covers xs.size
  split <;> omega

/-- An unpaired survivor needs no arithmetic. This also applies to a
    singleton containing a signed zero or a noncanonical NaN bit pattern. -/
theorem subtree_carry (add : α → α → α) (xs : Array α) (k base : Nat)
    (h : xs.size ≤ base + 2^k) :
    subtree add (fun p => xs[p]?) (k+1) base =
      subtree add (fun p => xs[p]?) k base := by
  rw [subtree, (subtree_eq_none add xs k _).mpr h, merge_none_right]

/-- Run the same tree on singleton PID lists to observe every input,
    including its order and multiplicity, even when values are equal. -/
def leaves (n k base : Nat) : List Nat :=
  (subtree (· ++ ·) (fun p => if p < n then some [p] else none) k base).getD []

private theorem append_merge (x y : Option (List Nat)) :
    (merge (· ++ ·) x y).getD [] = x.getD [] ++ y.getD [] := by
  cases x <;> cases y <;> simp [merge]

/-- Exact half-open interval [base, min (base + 2^k) n). -/
theorem leaves_interval (n k base : Nat) :
    leaves n k base = ((List.range n).drop base).take (2^k) := by
  induction k generalizing base with
  | zero =>
    rw [leaves, subtree, Nat.pow_zero, List.take_one, List.head?_drop]
    split
    · next h => rw [List.getElem?_range h]; rfl
    · next h => rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]; rfl
  | succ k ih =>
    rw [leaves, subtree, append_merge, Nat.pow_succ, Nat.mul_two,
      List.take_add, List.drop_drop, ← ih, ← ih]
    rfl

theorem leaves_root (n : Nat) : leaves n (height n) 0 = List.range n := by
  rw [leaves_interval, List.drop_zero, List.take_of_length_le]
  simpa only [List.length_range] using height_covers n

theorem leaves_once (n pid : Nat) :
    (leaves n (height n) 0).count pid = if pid < n then 1 else 0 := by
  rw [leaves_root, List.count_range]

theorem reduce_leaves (n : Nat) :
    (reduce (· ++ ·) ((Array.range n).map fun pid => [pid])).getD [] = List.range n := by
  have leaf : (fun p => ((Array.range n).map fun pid => [pid])[p]?) =
      (fun p => if p < n then some [p] else none) := by
    funext p
    rw [Array.getElem?_map, Array.getElem?_range]
    split <;> rfl
  rw [reduce_eq_subtree, Array.size_map, Array.size_range, leaf]
  exact leaves_root n

/-! Distributed execution. A state stores the surviving values by rank
    and logical base PID. A receive is indexed by sender, receiver and
    right-child PID, with the round supplied by the enclosing execution.
    The owner map need not be injective or surjective. -/

variable {ρ : Type v} [DecidableEq ρ]

abbrev State (ρ : Type v) (α : Type u) := ρ → Nat → Option α
abbrev Receipts (ρ : Type v) (α : Type u) := ρ → ρ → Nat → Option α

def initial (xs : Array α) (owner : Nat → ρ) : State ρ α :=
  fun rank p => if p < xs.size ∧ owner p = rank then xs[p]? else none

/-- One rank's part of a round. Both the local and received operands
    come from the previous round. An absent partner needs no message. -/
def advance (add : α → α → α) (n : Nat) (owner : Nat → ρ) (k : Nat)
    (prev : State ρ α) (received : Receipts ρ α) : State ρ α :=
  fun rank p =>
    if p < n ∧ 2^(k+1) ∣ p ∧ owner p = rank then
      let q := p + 2^k
      if q < n then
        let right := if owner q = rank then prev rank q else received (owner q) rank q
        merge add (prev rank p) right
      else prev rank p
    else none

/-- Obligations for a run with arbitrary intermediate states and messages.
    Delivery is required only for real cross-rank edges. -/
structure Execution (add : α → α → α) (xs : Array α) (owner : Nat → ρ)
    (state : Nat → State ρ α) (received : Nat → Receipts ρ α) : Prop where
  start : state 0 = initial xs owner
  step : ∀ k, k < height xs.size →
    state (k+1) = advance add xs.size owner k (state k) (received k)
  delivered : ∀ k p, k < height xs.size → 2^(k+1) ∣ p → p + 2^k < xs.size →
    owner (p + 2^k) ≠ owner p →
    received k (owner (p + 2^k)) (owner p) (p + 2^k) =
      state k (owner (p + 2^k)) (p + 2^k)

section

variable {add : α → α → α} {xs : Array α} {owner : Nat → ρ}
  {state : Nat → State ρ α} {received : Nat → Receipts ρ α}

/-- At every stage each live interval has exactly one representative.
    Its value has precisely the reference parenthesization, even if the
    right operand crossed a rank boundary. -/
theorem Execution.project (run : Execution add xs owner state received)
    (k : Nat) (hk : k ≤ height xs.size) (rank : ρ) (p : Nat) :
    state k rank p = if p < xs.size ∧ 2^k ∣ p ∧ owner p = rank then
      subtree add (fun pid => xs[pid]?) k p else none := by
  induction k generalizing rank p with
  | zero => rw [run.start]; simp [initial, subtree]
  | succ k ih =>
    rw [run.step k hk]
    unfold advance
    split
    · next active =>
      obtain ⟨hp, aligned, rfl⟩ := active
      have prior : 2^k ∣ p :=
        Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ k)) aligned
      have prev := ih (Nat.le_of_succ_le hk)
      have left := prev (owner p) p
      rw [ite_eq_left ⟨hp, prior, rfl⟩] at left
      dsimp only
      rw [left]
      by_cases hr : p + 2^k < xs.size
      · have right := prev (owner (p + 2^k)) (p + 2^k)
        rw [ite_eq_left ⟨hr, Nat.dvd_add prior (Nat.dvd_refl _), rfl⟩] at right
        rw [ite_eq_left hr, subtree]
        split
        · next same => rw [same] at right; rw [right]
        · next remote => rw [run.delivered k p hk aligned hr remote, right]
      · rw [ite_eq_right hr, subtree_carry add xs k p (Nat.le_of_not_gt hr)]
    · rfl

theorem Execution.row (run : Execution add xs owner state received)
    (k : Nat) (hk : k ≤ height xs.size) (i : Nat) :
    state k (owner (i * 2^k)) (i * 2^k) = (level add xs k)[i]? := by
  rw [run.project k hk, level_get]
  by_cases h : i * 2^k < xs.size
  · rw [ite_eq_left ⟨h, Nat.dvd_mul_left _ _, rfl⟩]
  · rw [ite_eq_right (fun live => h live.1), (subtree_eq_none add xs k _).mpr (Nat.le_of_not_gt h)]

theorem Execution.live (run : Execution add xs owner state received)
    (k : Nat) (hk : k ≤ height xs.size) (rank : ρ) (p : Nat) :
    state k rank p ≠ none ↔ p < xs.size ∧ 2^k ∣ p ∧ owner p = rank := by
  rw [run.project k hk]
  split
  · next active =>
    rw [Ne, subtree_eq_none, Nat.not_le]
    exact iff_of_true active.1 active
  · next inactive => simp [inactive]

/-- Connect two compact row entries to the values used by the ranks.
    For a remote pair the received payload is the right child's value. -/
theorem Execution.pair (run : Execution add xs owner state received)
    (k i : Nat) (hk : k < height xs.size) {x y : α}
    (hx : (level add xs k)[2*i]? = some x)
    (hy : (level add xs k)[2*i+1]? = some y) :
    state k (owner (2*i * 2^k)) (2*i * 2^k) = some x ∧
    state k (owner ((2*i+1) * 2^k)) ((2*i+1) * 2^k) = some y ∧
    (owner (2*i * 2^k) ≠ owner ((2*i+1) * 2^k) →
      received k (owner ((2*i+1) * 2^k)) (owner (2*i * 2^k)) ((2*i+1) * 2^k) = some y) ∧
    state (k+1) (owner (2*i * 2^k)) (2*i * 2^k) = some (add x y) := by
  have left := (run.row k (Nat.le_of_lt hk) (2*i)).trans hx
  have right := (run.row k (Nat.le_of_lt hk) (2*i+1)).trans hy
  refine ⟨left, right, ?_, ?_⟩
  · intro remote
    obtain ⟨inBounds, _⟩ := Array.getElem?_eq_some_iff.mp hy
    have live := (level_has_index add xs k _).mp inBounds
    have aligned : 2^(k+1) ∣ 2*i * 2^k := by
      rw [left_pid]
      exact Nat.dvd_mul_left _ _
    rw [right_pid] at live remote right ⊢
    exact (run.delivered k _ hk aligned live (Ne.symm remote)).trans right
  · rw [left_pid, run.row _ hk i, level_succ_get, hx, hy]
    rfl

theorem Execution.carry (run : Execution add xs owner state received)
    (k i : Nat) (hk : k < height xs.size) {x : α}
    (hx : (level add xs k)[2*i]? = some x)
    (hy : (level add xs k)[2*i+1]? = none) :
    state (k+1) (owner (2*i * 2^k)) (2*i * 2^k) = some x := by
  rw [left_pid, run.row _ hk i, level_succ_get, hx, hy, merge_none_right]

/-- Changing the rank type, number of ranks or placement preserves every
    intermediate subtree whenever the input array is the same. -/
theorem Execution.placement_independent (run : Execution add xs owner state received)
    {σ : Type w} [DecidableEq σ] {other : Nat → σ} {s : Nat → State σ α}
    {messages : Nat → Receipts σ α} (run' : Execution add xs other s messages)
    (k : Nat) (hk : k ≤ height xs.size) (i : Nat) :
    state k (owner (i * 2^k)) (i * 2^k) = s k (other (i * 2^k)) (i * 2^k) :=
  (run.row k hk i).trans (run'.row k hk i).symm

/-- Only the owner of PID zero can have a final value. This includes
    empty ranks and a physical root other than rank zero. -/
theorem Execution.final (run : Execution add xs owner state received)
    (rank : ρ) (p : Nat) :
    state (height xs.size) rank p =
      if p = 0 ∧ owner 0 = rank then reduce add xs else none := by
  by_cases root : p = 0 ∧ owner 0 = rank
  · rw [ite_eq_left root]
    obtain ⟨rfl, rfl⟩ := root
    simpa only [Nat.zero_mul, reduce_eq_level] using run.row (height xs.size) (Nat.le_refl _) 0
  · rw [ite_eq_right root, run.project _ (Nat.le_refl _), ite_eq_right]
    rintro ⟨inBounds, aligned, here⟩
    have zero : p = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      exact Nat.not_le_of_gt inBounds (Nat.le_trans (height_covers xs.size)
        (Nat.le_of_dvd pos aligned))
    exact root ⟨zero, zero ▸ here⟩

end

/-- The concrete recurrence for a reliable network. Only `reduce` is
    needed by the array interpreter. -/
def distributed (add : α → α → α) (xs : Array α) (owner : Nat → ρ) :
    Nat → State ρ α
  | 0 => initial xs owner
  | k+1 =>
    let prev := distributed add xs owner k
    advance add xs.size owner k prev (fun sender _ pid => prev sender pid)

theorem distributed_execution (add : α → α → α) (xs : Array α) (owner : Nat → ρ) :
    Execution add xs owner (distributed add xs owner)
      (fun k sender _ pid => distributed add xs owner k sender pid) := by
  constructor <;> intros <;> rfl

theorem reduce_distributed (add : α → α → α) (xs : Array α) (owner : Nat → ρ) :
    distributed add xs owner (height xs.size) (owner 0) 0 = reduce add xs := by
  simpa using (distributed_execution add xs owner).final (owner 0) 0

end LLVOS.Butterfly
