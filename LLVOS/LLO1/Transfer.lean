module

public import LLVOS.LLO1.Program

@[expose] public section

namespace LLVOS.LLO1

/-- The logical old value is required if any block loads the argument,
    independently of a lane's branch decisions or the executing rank. -/
def Function.needsSnapshot (f : Function) (i : Nat) : Bool :=
  f.blocks.any fun b => b.body.any fun op =>
    match op with | .load _ _ x _ => x == i | _ => false

theorem snapshot_iff {f : Function} {i : Nat} :
    f.needsSnapshot i = true ↔
      ∃ b ∈ f.blocks, ∃ d ty index, Action.load d ty i index ∈ b.body := by
  simp only [Function.needsSnapshot, Array.any_eq_true']
  constructor
  · rintro ⟨b, hb, op, hop, h⟩
    cases op <;> simp at h
    subst i
    exact ⟨b, hb, _, _, _, hop⟩
  · rintro ⟨b, hb, d, ty, index, h⟩
    exact ⟨b, hb, .load d ty i index, h, by simp⟩

/-- Only direct uses of the kernel's built-in index qualify. A computed
    index, even in a conditional block, requires a complete snapshot. -/
def Function.readMode (f : Function) (i : Nat) : ABI.Read :=
  if !f.needsSnapshot i then .unused
  else if f.blocks.all (fun b => b.body.all fun a => match a with
      | .load _ _ x n => x != i || n == .reg f.params.size
      | _ => true) then .index
  else .snapshot

theorem index_reads_iff {f : Function} {i : Nat} :
    f.readMode i = .index ↔ f.needsSnapshot i = true ∧
      ∀ b ∈ f.blocks, ∀ d ty n, Action.load d ty i n ∈ b.body → n = .reg f.params.size := by
  unfold Function.readMode
  by_cases used : f.needsSnapshot i = true
  · have decision (b : Bool) :
        (if b then ABI.Read.index else .snapshot) = .index ↔ b = true := by cases b <;> simp
    simp only [used, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decision, true_and]
    simp only [Array.all_eq_true']
    constructor
    · intro h b hb d ty n hn
      simpa using h b hb (.load d ty i n) hn
    · intro h b hb a ha
      cases a with
      | load d ty x n =>
        by_cases eq : x = i
        · subst x
          simp [h b hb d ty n ha]
        · simp [eq]
      | _ => rfl
  · simp [used]

/- The native CPU runner implements this arithmetic in LLO1Runtime.cpp.
   The model below works in element coordinates for all supported widths. -/
namespace Partition

/-- First global element assigned to process p. Adjacent cuts delimit
    its half-open interval, including empty tails when count > n. -/
def cut (n count p : Nat) : Nat := n / count * p + min p (n % count)

/-- The inverse used by the native owner and snapshot routines. -/
def owner (n count i : Nat) : Nat :=
  let q := n / count
  let r := n % count
  let long := (q + 1) * r
  if i < long then i / (q + 1) else r + (i - long) / q

theorem cut_mono (n count : Nat) {a b : Nat} (h : a ≤ b) :
    cut n count a ≤ cut n count b := by
  unfold cut
  have := Nat.mul_le_mul_left (n / count) h
  omega

theorem cut_end (n : Nat) {count : Nat} (pos : 0 < count) :
    cut n count count = n := by
  unfold cut
  rw [Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt n pos)), Nat.div_add_mod']

theorem owner_bounds {n count i : Nat} (valid : i < n) :
    cut n count (owner n count i) ≤ i ∧ i < cut n count (owner n count i + 1) := by
  let q := n / count
  let r := n % count
  have total : q * count + r = n := Nat.div_add_mod' n count
  change (q * owner n count i + min (owner n count i) r ≤ i ∧
    i < q * (owner n count i + 1) + min (owner n count i + 1) r)
  by_cases before : i < (q + 1) * r
  · have selected : owner n count i = i / (q + 1) := by
      change (if i < (q + 1) * r then i / (q + 1) else r + (i - (q + 1) * r) / q) = _
      simp [before]
    have h := Nat.div_lt_of_lt_mul before
    have lo := Nat.mul_div_le i (q + 1)
    have hi : i < (q + 1) * (i / (q + 1) + 1) := Nat.lt_mul_div_succ i (Nat.succ_pos q)
    rw [Nat.add_mul, Nat.one_mul] at lo hi
    rw [selected]
    omega
  · have positive : 0 < q := by
      apply Nat.pos_of_ne_zero
      intro z
      simp [z] at before total
      omega
    let t := i - (q + 1) * r
    have selected : owner n count i = r + t / q := by
      change (if i < (q + 1) * r then i / (q + 1) else r + (i - (q + 1) * r) / q) = _
      simp [before, t]
    have lo := Nat.mul_div_le t q
    have hi := Nat.lt_mul_div_succ t positive
    have diff : t + (q * r + r) = i := by
      unfold t
      rw [Nat.add_mul, Nat.one_mul] at before ⊢
      omega
    rw [selected, Nat.min_eq_right (Nat.le_add_right r (t / q)),
      Nat.min_eq_right (Nat.le_trans (Nat.le_add_right r (t / q)) (Nat.le_succ _)),
      Nat.mul_add q r, Nat.mul_add q _ 1, Nat.mul_add q r, Nat.mul_one]
    rw [Nat.mul_add, Nat.mul_one] at hi
    omega

theorem owner_unique {n count i : Nat} (pos : 0 < count) (valid : i < n) :
    owner n count i < count ∧
      ∀ p, cut n count p ≤ i → i < cut n count (p + 1) → p = owner n count i := by
  obtain ⟨lo, hi⟩ := owner_bounds (count := count) valid
  constructor
  · apply Classical.byContradiction
    intro h
    have b := cut_mono n count (Nat.le_of_not_lt h)
    rw [cut_end n pos] at b
    omega
  · intro p a b
    rcases Nat.lt_trichotomy p (owner n count i) with h | h | h
    · have m := cut_mono n count (Nat.succ_le_of_lt h)
      simp only [Nat.succ_eq_add_one] at m
      omega
    · exact h
    · have m := cut_mono n count (Nat.succ_le_of_lt h)
      simp only [Nat.succ_eq_add_one] at m
      omega


/-- Every index of a possibly unaligned snapshot has exactly one source
    process and hence one broadcast root under an agreed placement.
    Ranks without local elements use the same root for this transfer. -/
theorem snapshot_source {n count start len offset ranks : Nat} (host : Fin count → Fin ranks)
    (pos : 0 < count) (inside : start + len ≤ n) (index : offset < len) :
    ∃ p : Fin count, ∀ j : Fin count,
      (max start (cut n count j) ≤ start + offset ∧
       start + offset < min (start + len) (cut n count (j.val + 1))) ↔
        j = p ∧ host j = host p := by
  have valid : start + offset < n := by omega
  obtain ⟨bound, unique⟩ := owner_unique pos valid
  obtain ⟨lo, hi⟩ := owner_bounds (count := count) valid
  refine ⟨⟨owner n count (start + offset), bound⟩, ?_⟩
  intro j
  constructor
  · rintro ⟨a, b⟩
    have eq := unique j.val (by omega) (by omega)
    have same : j = (⟨_, bound⟩ : Fin count) := Fin.ext eq
    exact ⟨same, congrArg host same⟩
  · rintro ⟨rfl, _⟩
    simp only
    omega

/-- An aligned input and the first output share a root length and a
    slice interval. Within their common chunk, subtracting the first
    relative lane is in bounds and recovers the same global element. -/
theorem local_offset {n count p start len lane : Nat}
    (inside : lane < len)
    (lo : cut n count p ≤ start + lane)
    (hi : start + lane < cut n count (p + 1)) :
    let first := max start (cut n count p)
    let last := min (start + len) (cut n count (p + 1))
    let offset := lane - (first - start)
    offset < last - first ∧ first + offset = start + lane := by
  dsimp
  omega

end Partition
end LLVOS.LLO1
