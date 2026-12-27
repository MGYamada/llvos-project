module

public import LLVOS.IR

@[expose] public section

/-! CPU placement and its specification. A physical address is an MPI rank
    and an i64 offset within one allocation. The proof-only expansion into
    individual addresses never runs during specialization. -/

namespace LLVOS.Storage
open FinSystem Memory

variable {S : FinSystem} {n : Nat}

/-- The first r owners receive one extra word. Cursors are in words and
    advance independently on each rank. The stored ranges are in bytes. -/
def pack (φ : Hom S (flat n)) (q : Nat) :
    List S.Node → Nat → Vector Nat n → List (Shard S)
  | [], _, _ => []
  | x :: xs, r, cursor =>
    let len := q + min r 1
    if len = 0 then [] else
      let owner : Fin n := φ.node x
      let base := cursor[owner.val]
      ⟨x, owner.val, ⟨8 * base, 8 * len⟩⟩ ::
        pack φ q xs (r - 1) (cursor.set owner.val (base + len))

/-- Keep only the per-rank cursors and the reversed output while walking
    a large allocation. The logical order is restored on termination. -/
def packTR (φ : Hom S (flat n)) (q : Nat) (xs : List S.Node) (r : Nat)
    (cursor : Vector Nat n) : List (Shard S) :=
  go xs r cursor []
where
  go : List S.Node → Nat → Vector Nat n → List (Shard S) → List (Shard S)
    | [], _, _, acc => acc.reverse
    | x :: tail, rem, cur, acc =>
      let len := q + min rem 1
      if len = 0 then acc.reverse else
        let owner : Fin n := φ.node x
        let base := cur[owner.val]
        go tail (rem - 1) (cur.set owner.val (base + len))
          (⟨x, owner.val, ⟨8 * base, 8 * len⟩⟩ :: acc)

@[csimp] theorem pack_eq_packTR : @pack = @packTR := by
  funext S n φ q xs r cursor
  have loop (ys : List S.Node) (rem : Nat) (cur : Vector Nat n) (acc : List (Shard S)) :
      packTR.go φ q ys rem cur acc = acc.reverse ++ pack φ q ys rem cur := by
    induction ys generalizing rem cur acc with
    | nil => simp [packTR.go, pack]
    | cons y ys ih =>
      rw [packTR.go, pack]
      dsimp only
      split <;> simp [ih]
  simp [packTR, loop]

def shards (φ : Hom S (flat n)) (total : Nat) : List (Shard S) :=
  let nodes := S.nodes.list ()
  pack φ (total / nodes.length) nodes (total % nodes.length) (.replicate n 0)

def parts (φ : Hom S (flat n)) (v : Slice) : List (Shard S) :=
  fragments (shards φ v.total) v.bytes.start v.bytes.length

abbrev Address := Nat × Nat

def addresses (s : Shard S) : List Address :=
  (List.range' (s.bytes.start / 8) (s.bytes.length / 8)).map (s.device, ·)

def cells (ss : List (Shard S)) := ss.flatMap addresses

@[simp] theorem cells_nil : cells ([] : List (Shard S)) = [] := rfl
@[simp] theorem cells_cons (s : Shard S) (ss : List (Shard S)) :
    cells (s :: ss) = addresses s ++ cells ss := rfl

theorem pack_length (φ : Hom S (flat n)) (q : Nat) (xs : List S.Node) (r : Nat)
    (cursor : Vector Nat n) :
    (cells (pack φ q xs r cursor)).length = xs.length * q + min r xs.length := by
  induction xs generalizing r cursor with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [pack]
    dsimp only
    split
    · simp only [cells_nil, List.length_nil, List.length_cons, Nat.succ_mul]
      have : q = 0 := by omega
      rw [this, Nat.mul_zero]
      omega
    · simp only [cells_cons, List.length_append, addresses, List.length_map, List.length_range',
        ih, List.length_cons, Nat.succ_mul]
      omega

theorem shards_length (φ : Hom S (flat n)) (total : Nat)
    (nonempty : 0 < (S.nodes.list ()).length) :
    (cells (shards φ total)).length = total := by
  unfold shards
  rw [pack_length, Nat.min_eq_left (Nat.le_of_lt (Nat.mod_lt total nonempty)), Nat.div_add_mod]

theorem pack_aligned (φ : Hom S (flat n)) (q : Nat) (xs : List S.Node) (r : Nat)
    (cursor : Vector Nat n) (s : Shard S) (hs : s ∈ pack φ q xs r cursor) :
    s.device = (φ.node s.owner).val ∧
    ∃ start len, s.bytes = ⟨8 * start, 8 * len⟩ ∧ 0 < len := by
  induction xs generalizing r cursor with
  | nil => simp [pack] at hs
  | cons x xs ih =>
    rw [pack] at hs
    dsimp only at hs
    split at hs
    · contradiction
    rcases List.mem_cons.mp hs with h | h
    · subst s
      exact ⟨rfl, _, _, rfl, by omega⟩
    · exact ih _ _ h

theorem pack_lower (φ : Hom S (flat n)) (q : Nat) (xs : List S.Node) (r : Nat)
    (cursor : Vector Nat n) {a : Address} (ha : a ∈ cells (pack φ q xs r cursor)) :
    ∃ h : a.1 < n, cursor[a.1] ≤ a.2 := by
  induction xs generalizing r cursor with
  | nil => simp [pack] at ha
  | cons x xs ih =>
    rw [pack] at ha
    dsimp only at ha
    split at ha
    · contradiction
    rw [cells_cons] at ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
      have := List.mem_range'.mp hk
      refine ⟨(φ.node x).isLt, ?_⟩
      simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 8)] at this
      dsimp
      omega
    · obtain ⟨hi, hlo⟩ := ih _ _ h
      rw [Vector.getElem_set] at hlo
      refine ⟨hi, ?_⟩
      split at hlo <;> simp_all only <;> omega

theorem pack_nodup (φ : Hom S (flat n)) (q : Nat) (xs : List S.Node) (r : Nat)
    (cursor : Vector Nat n) :
    (cells (pack φ q xs r cursor)).Nodup := by
  induction xs generalizing r cursor with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [pack]
    dsimp only
    split
    · exact .nil
    rw [cells_cons]
    apply List.nodup_append.mpr
    refine ⟨?_, ih _ _, ?_⟩
    · apply List.pairwise_map.mpr
      exact (List.nodup_range' ..).imp fun h he => h (congrArg Prod.snd he)
    · intro a ha b hb eq
      subst b
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, lo⟩ := pack_lower _ _ _ _ _ hb
      obtain ⟨k, hk, he⟩ := List.mem_range'.mp hi
      simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 8),
        Vector.getElem_set_self] at lo hk he
      omega

theorem shards_nodup (φ : Hom S (flat n)) (total : Nat) :
    (cells (shards φ total)).Nodup :=
  pack_nodup _ _ _ _ _

theorem take_words (i n b : Nat) :
    (List.range' b n).take i = List.range' b (min i n) := by
  by_cases h : i ≤ n
  · rw [Nat.min_eq_left h]
    have cut : List.range' b n = List.range' b i ++ List.range' (b+i) (n-i) := by
      rw [List.range'_append_1, Nat.add_sub_of_le h]
    rw [cut, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by simp; omega)]

/-- The production byte-level fragmenter keeps exactly the original
    addresses in the requested word interval, in their logical order. -/
theorem cells_fragments (ss : List (Shard S))
    (aligned : ∀ s ∈ ss, ∃ b k, s.bytes = ⟨8*b, 8*k⟩)
    (i len : Nat) :
    cells (fragments ss (8*i) (8*len)) = ((cells ss).drop i).take len := by
  induction ss generalizing i len with
  | nil => simp [fragments]
  | cons s ss ih =>
    obtain ⟨base, k, hb⟩ := aligned s (by simp)
    have tail := ih (fun t ht => aligned t (List.mem_cons_of_mem _ ht))
    have hs : addresses s = (List.range' base k).map (s.device, ·) := by
      simp [addresses, hb]
    rw [cells_cons, hs, fragments]
    split
    · rename_i skip
      rw [hb] at skip
      have le : k ≤ i := by dsimp at skip; omega
      rw [hb, List.drop_append, List.drop_eq_nil_of_le (by simpa), List.nil_append,
        List.length_map, List.length_range']
      exact (show cells (fragments ss (8*i - 8*k) (8*len)) = _ by
        rw [← Nat.mul_sub, tail])
    · rename_i inside
      rw [hb] at inside
      have lt : i < k := by dsimp at inside; omega
      split
      · rename_i zero
        have : len = 0 := by omega
        simp [this]
      · rw [cells_cons, hb]
        dsimp only
        rw [← Nat.mul_sub, Nat.mul_min_mul_left, ← Nat.mul_add,
            ← Nat.mul_sub, show 0 = 8 * 0 from rfl, tail]
        rw [List.drop_append_of_le_length (by simp; omega), ← List.map_drop,
          List.drop_range', List.take_append, ← List.map_take, take_words]
        simp [addresses, Nat.mul_comm]
        omega

theorem parts_cells (φ : Hom S (flat n)) (v : Slice) :
    cells (parts φ v) = ((cells (shards φ v.total)).drop v.first).take v.count := by
  apply cells_fragments
  intro s hs
  obtain ⟨_, b, k, hb, _⟩ := pack_aligned _ _ _ _ _ s hs
  exact ⟨b, k, hb⟩

theorem parts_nodup (φ : Hom S (flat n)) (v : Slice) :
    (cells (parts φ v)).Nodup := by
  rw [parts_cells]
  exact (List.take_sublist ..).nodup ((List.drop_sublist ..).nodup (shards_nodup ..))

/-- The local arena reservation used by the allocator is exact on every
    rank, including ranks with an empty fiber or a zero-byte allocation. -/
def slots (ss : List (Shard S)) (rank : Nat) : List Nat :=
  ((cells ss).filter fun a => a.1 == rank).map Prod.snd

theorem pack_slots (φ : Hom S (flat n)) (q : Nat) (xs : List S.Node) (r : Nat)
    (cursor : Vector Nat n) (rank : Fin n) :
    slots (pack φ q xs r cursor) rank.val =
    List.range' cursor[rank.val]
      (capacity ((pack φ q xs r cursor).filter (·.device == rank.val)) / 8) := by
  induction xs generalizing r cursor with
  | nil => simp [pack, slots, capacity]
  | cons x xs ih =>
    rw [pack]
    dsimp only
    split
    · simp [slots, capacity]
    have cons (s : Shard S) (ss : List (Shard S)) :
        slots (s :: ss) rank.val =
        (if s.device == rank.val then List.range' (s.bytes.start/8) (s.bytes.length/8) else []) ++
          slots ss rank.val := by
      unfold slots
      rw [cells_cons, List.filter_append, List.map_append]
      by_cases eq : s.device = rank.val <;>
        simp [addresses, List.filter_map, Function.comp_def, eq, List.map_map]
    rw [cons, ih, List.filter_cons]
    by_cases same : (φ.node x).val = rank.val
    · simp only [same, beq_self_eq_true, ite_true, capacity, Vector.getElem_set_self,
        Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
      rw [List.range'_append_1]
      congr 1 <;> omega
    · simp [same, Vector.getElem_set_ne _ _ same]

theorem arena_exact (φ : Hom S (flat n)) (total : Nat) (r : Fin n) :
    slots (shards φ total) r.val =
      List.range' 0 (capacity ((shards φ total).filter (·.device == r.val)) / 8) := by
  unfold shards
  rw [pack_slots, Vector.getElem_replicate]

theorem address_bounds (φ : Hom S (flat n)) (total : Nat) {a : Address}
    (mem : a ∈ cells (shards φ total)) :
    a.1 < n ∧ a.2 < capacity ((shards φ total).filter (·.device == a.1)) / 8 := by
  obtain ⟨h, _⟩ := pack_lower _ _ _ _ _ mem
  have hm : a.2 ∈ slots (shards φ total) a.1 :=
    List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨mem, by simp⟩, rfl⟩
  have eq := arena_exact φ total ⟨a.1, h⟩
  simp only at eq
  rw [eq] at hm
  obtain ⟨i, hi, he⟩ := List.mem_range'.mp hm
  exact ⟨h, by omega⟩

theorem part_owner (φ : Hom S (flat n)) (v : Slice) (s : Shard S) (hs : s ∈ parts φ v) :
    s.device = (φ.node s.owner).val := by
  obtain ⟨_, origin, hm, h, h', _⟩ := fragments_contained _ _ _ _ hs
  rw [h', h]
  exact (pack_aligned _ _ _ _ _ origin hm).1

end LLVOS.Storage
