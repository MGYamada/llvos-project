module

public import FinSystem
public import CoTangent

@[expose] public section

/-! Logical memory ranges are measured in bytes. Arithmetic uses Nat until
    the adapter checks the target's representable sizes. -/

namespace LLVOS.Memory

structure Range where
  start : Nat
  length : Nat
  deriving Repr, DecidableEq

def Range.stop (r : Range) := r.start + r.length

def Range.disjoint (a b : Range) : Prop := a.stop ≤ b.start ∨ b.stop ≤ a.start

def Range.split (r : Range) (k : Nat) : Range × Range :=
  (⟨r.start, k⟩, ⟨r.start + k, r.length-k⟩)

theorem Range.split_spec (r : Range) (k : Nat) (h : k ≤ r.length) :
    (r.split k).1.disjoint (r.split k).2 ∧
    (r.split k).1.start = r.start ∧ (r.split k).2.stop = r.stop ∧
    (r.split k).1.length + (r.split k).2.length = r.length := by
  refine ⟨Or.inl (Nat.le_refl _), rfl, ?_, ?_⟩ <;> simp only [stop, split] <;> omega

/-- A reserved interval in a memory arena. Device numbers identify unique
    physical memory budgets, even when several ranks share one device. -/
structure Shard (S : FinSystem) where
  owner : S.Node
  device : Nat
  bytes : Range

variable {S T : FinSystem}

def capacity : List (Shard S) → Nat
  | [] => 0
  | s :: ss => s.bytes.length + capacity ss

def capacityTR (ss : List (Shard S)) : Nat :=
  ss.foldl (fun total s => total + s.bytes.length) 0

@[csimp] theorem capacity_eq_capacityTR : @capacity = @capacityTR := by
  funext S ss
  have sum (xs : List (Shard S)) (n : Nat) :
      xs.foldl (fun total s => total + s.bytes.length) n = n + capacity xs := by
    induction xs generalizing n with
    | nil => simp [capacity]
    | cons s xs ih => simp [capacity, ih, Nat.add_assoc]
  simp [capacityTR, sum]

/-- Reject invalid backing ranges and duplicate reservations before publishing
    a logical region. Logical order is the order of the shard list. -/
def valid (budget : Nat → Nat) : List (Shard S) → Bool
  | [] => true
  | s :: ss =>
    0 < s.bytes.length && s.bytes.stop ≤ budget s.device &&
    ss.all (fun t => s.device != t.device || s.bytes.stop ≤ t.bytes.start ||
      t.bytes.stop ≤ s.bytes.start) && valid budget ss

structure Region (S : FinSystem) where
  id : Nat
  generation : Nat
  shards : List (Shard S)
  budget : Nat → Nat
  reserved : valid budget shards = true

/-- A capability names the allocation and its generation, never a pointer. -/
structure View where
  id : Nat
  generation : Nat
  bytes : Range
  deriving Repr, DecidableEq

def fragments : List (Shard S) → Nat → Nat → List (Shard S)
  | [], _, _ => []
  | s :: ss, offset, count =>
    if offset ≥ s.bytes.length then
      fragments ss (offset - s.bytes.length) count
    else if count = 0 then []
    else
      let n := min count (s.bytes.length - offset)
      { s with bytes := ⟨s.bytes.start + offset, n⟩ } :: fragments ss 0 (count - n)

/-- Accumulate fragments backwards to keep the native stack independent
    of the number of owners, including for whole-region windows. -/
def fragmentsTR (ss : List (Shard S)) (offset count : Nat) : List (Shard S) :=
  go ss offset count []
where
  go : List (Shard S) → Nat → Nat → List (Shard S) → List (Shard S)
    | [], _, _, acc => acc.reverse
    | s :: tail, i, k, acc =>
      if i ≥ s.bytes.length then go tail (i - s.bytes.length) k acc
      else if k = 0 then acc.reverse
      else
        let n := min k (s.bytes.length - i)
        go tail 0 (k - n) ({ s with bytes := ⟨s.bytes.start + i, n⟩ } :: acc)

@[csimp] theorem fragments_eq_fragmentsTR : @fragments = @fragmentsTR := by
  funext S ss offset count
  have loop (xs : List (Shard S)) (i k : Nat) (acc : List (Shard S)) :
      fragmentsTR.go xs i k acc = acc.reverse ++ fragments xs i k := by
    induction xs generalizing i k acc with
    | nil => simp [fragmentsTR.go, fragments]
    | cons s xs ih =>
      rw [fragmentsTR.go, fragments]
      split
      · exact ih ..
      split <;> simp [ih]
  simp [fragmentsTR, loop]

def Region.resolve (r : Region S) (v : View) : Except String (List (Shard S)) := do
  if r.id != v.id || r.generation != v.generation then throw "stale memory view"
  if v.bytes.stop > capacity r.shards then throw "window exceeds logical region"
  return fragments r.shards v.bytes.start v.bytes.length

theorem fragments_length (shards : List (Shard S)) (offset count : Nat)
    (h : offset + count ≤ capacity shards) :
    capacity (fragments shards offset count) = count := by
  induction shards generalizing offset count with
  | nil => simp only [capacity] at h; simp [fragments, capacity]; omega
  | cons s ss ih =>
    simp only [capacity] at h
    rw [fragments]
    split
    · apply ih; omega
    split
    · simp_all [capacity]
    · simp only [capacity]
      rw [ih 0 _ (by omega)]
      omega

theorem fragments_contained (shards : List (Shard S)) (offset count : Nat)
    (x : Shard S) (h : x ∈ fragments shards offset count) :
    0 < x.bytes.length ∧ ∃ s ∈ shards, x.owner = s.owner ∧ x.device = s.device ∧
      s.bytes.start ≤ x.bytes.start ∧ x.bytes.stop ≤ s.bytes.stop := by
  induction shards generalizing offset count with
  | nil => simp [fragments] at h
  | cons s ss ih =>
    have tail : ∀ i j, x ∈ fragments ss i j → 0 < x.bytes.length ∧
        ∃ y ∈ s :: ss, x.owner = y.owner ∧ x.device = y.device ∧
          y.bytes.start ≤ x.bytes.start ∧ x.bytes.stop ≤ y.bytes.stop := by
      intro i j hm
      obtain ⟨hp, y, hy, hr⟩ := ih i j hm
      exact ⟨hp, y, List.mem_cons_of_mem _ hy, hr⟩
    rw [fragments] at h
    split at h
    · exact tail _ _ h
    split at h
    · contradiction
    · cases List.mem_cons.mp h with
      | inl he =>
        subst x
        refine ⟨by simp only; omega, s, by simp, rfl, rfl, ?_, ?_⟩ <;>
          simp only [Range.stop] <;> omega
      | inr hm => exact tail _ _ hm

/-- Evidence for one participant pair and operation, supplied by validated
    runtime adapters. Unknown capabilities default to unavailable. -/
structure Capabilities where
  localAccess : Bool := false
  sameHost : Bool := false
  mapping : Bool := false
  winCreate : Bool := false
  get : Bool := false
  put : Bool := false
  pointToPoint : Bool := false
  staging : Bool := false
  deriving Repr

inductive Backend where
  | localView | importedMapping | mpiWindow | messages | stagedMessages
  deriving Repr, DecidableEq

structure Realization where
  backend : Backend
  ownerReduction : Bool
  deriving Repr, DecidableEq

/-- A logical window may have a different realization for each fragment.
    Accumulation always reduces at the owner, even for colocated fragments. -/
def select [DecidableEq T.Node] (φ : FinSystem.Hom S T) (user owner : S.Node)
    (op : CoTangent.Borrow Nat) (caps : Capabilities) : Except String Realization := do
  let colocated := decide (φ.node user = φ.node owner)
  if colocated && caps.localAccess then return ⟨.localView, op.group?.isSome⟩
  if op.group?.isNone then
    if !colocated && caps.sameHost && caps.mapping then return ⟨.importedMapping, false⟩
    let supported := if op == .read then caps.get else caps.put
    if caps.winCreate && supported then return ⟨.mpiWindow, false⟩
  if caps.pointToPoint then return ⟨.messages, op.group?.isSome⟩
  if caps.staging then return ⟨.stagedMessages, op.group?.isSome⟩
  throw "no admissible memory route"

end LLVOS.Memory
