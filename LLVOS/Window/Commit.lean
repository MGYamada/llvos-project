module

public import LLVOS.Window.Protocol

@[expose] public section

/-! Exact-once delivery. The key of a summand is its absolute operation
    position and logical PID. The allocation and element are selected by
    the owner address. Numeric equality alone cannot establish delivery. -/

namespace LLVOS.Window

open Storage
variable {S : FinSystem} {n : Nat} {d : Protocol.Direct S n} {w : Window}

abbrev Key := Nat × Nat
abbrev Snapshot := Key → UInt64

/-- A logical specification independent of rank assignment. -/
def requests (sites pids : List Nat) : List Key :=
  sites.flatMap fun site => pids.map (site, ·)

theorem requests_nodup {sites pids : List Nat} (hs : sites.Nodup) (hp : pids.Nodup) :
    (requests sites pids).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro site _
    apply List.pairwise_map.mpr
    exact hp.imp fun ne h => ne (congrArg Prod.snd h)
  · apply hs.imp
    intro i j ne a ha b hb eq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact ne (congrArg Prod.fst eq)

theorem mem_requests {sites pids : List Nat} {site pid : Nat} :
    (site, pid) ∈ requests sites pids ↔ site ∈ sites ∧ pid ∈ pids := by
  simp [requests, List.mem_flatMap]

/-- Exchanging the rank and instruction loops only permutes the summands. -/
theorem requests_append (sites xs ys : List Nat) :
    (requests sites xs ++ requests sites ys).Perm (requests sites (xs ++ ys)) := by
  induction sites with
  | nil => simp [requests]
  | cons site sites ih =>
    simp only [requests, List.flatMap_cons, List.map_append] at *
    simp only [List.append_assoc]
    apply List.Perm.append_left
    refine List.Perm.trans ?_ (List.Perm.append_left _ ih)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem grouped {α : Type} (groups : List α) (users : α → List Nat) (sites : List Nat) :
    (groups.flatMap fun r => requests sites (users r)).Perm
      (requests sites (groups.flatMap users)) := by
  induction groups with
  | nil => simp [requests]
  | cons r rs ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (ih.append_left _).trans (requests_append ..)

theorem perm_requests (sites : List Nat) {xs ys : List Nat} (h : xs.Perm ys) :
    (requests sites xs).Perm (requests sites ys) := by
  induction sites with
  | nil => exact .nil
  | cons i sites ih => exact (h.map (i, ·)).append ih

/-- What the adapter folds locally, one partial for each participating rank.
    No payload data are copied to build this proof specification. -/
def Plan.partials (plan : Plan d w) (sites : List Nat) : List (List Key) :=
  plan.ranks.map fun r => requests sites (w.user.localPids d r)

theorem Plan.partials_perm (plan : Plan d w) (sites : List Nat) :
    (plan.partials sites).flatten.Perm (requests sites (w.user.pids d)) := by
  unfold partials
  rw [← List.flatMap_def]
  exact (grouped _ _ _).trans (perm_requests _ plan.users)

/-- Enumerate the per-rank partials applied at one physical address, in
    fragment traversal order. Local and remote partials follow the same rule. -/
def Plan.atOwner (plan : Plan d w) (sites : List Nat) (a : Address) : List (List Key) :=
  plan.rows.flatMap fun row =>
    (addresses row.shard).flatMap fun here => if here = a then plan.partials sites else []

def rangeAt (d : Protocol.Direct S n) (v : Slice) : List Address :=
  ((cells (shards d.placement.toHom v.total)).drop v.first).take v.count

theorem once_at {α : Type} [DecidableEq α] {β : Type} (xs : List α) (a : α) (out : List β)
    (nd : xs.Nodup) :
    (xs.flatMap fun b => if b = a then out else []) = if a ∈ xs then out else [] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hne, nodup⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons, ih nodup]
    by_cases eq : x = a
    · subst a; simp [hne]
    · simp [eq, Ne.symm eq]

theorem Plan.atOwner_eq (plan : Plan d w) (sites : List Nat) (a : Address) :
    plan.atOwner sites a = if a ∈ rangeAt d w.view then plan.partials sites else [] := by
  unfold atOwner
  rw [← List.flatMap_assoc, plan.cells]
  apply once_at
  exact (List.take_sublist ..).nodup ((List.drop_sublist ..).nodup (shards_nodup ..))

def demand (d : Protocol.Direct S n) (w : Window) (sites : List Nat) (a : Address) :=
  if a ∈ rangeAt d w.view then requests sites (w.user.pids d) else []

theorem Plan.delivery (plan : Plan d w) (sites : List Nat) (a : Address) :
    (plan.atOwner sites a).flatten.Perm (demand d w sites a) := by
  rw [plan.atOwner_eq, demand]
  split
  · exact plan.partials_perm sites
  · exact .nil

/-- A rank and local address identify at most one logical word in the
    allocation. Thus overlapping windows have identical physical owners. -/
theorem in_range_iff (d : Protocol.Direct S n) (v : Slice) {i : Nat} {a : Address}
    (loc : (cells (shards d.placement.toHom v.total))[i]? = some a) :
    a ∈ rangeAt d v ↔ v.first ≤ i ∧ i < v.stop := by
  rw [rangeAt, List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, hj⟩
    rw [List.getElem?_take, List.getElem?_drop] at hj
    split at hj
    · have hi := (List.getElem?_eq_some_iff.mp loc).choose
      have eq := (List.Nodup.getElem?_inj hi (shards_nodup ..)).mp (loc.trans hj.symm)
      unfold Slice.stop
      omega
    · contradiction
  · rintro ⟨lo, hi⟩
    refine ⟨i-v.first, ?_⟩
    unfold Slice.stop at hi
    rw [List.getElem?_take, List.getElem?_drop, ite_eq_left (by omega), Nat.add_sub_of_le lo, loc]

theorem Plan.exactly_once (plan : Plan d w) {sites : List Nat} (hs : sites.Nodup)
    (site pid : Nat) {i : Nat} {a : Address}
    (loc : (Storage.cells (shards d.placement.toHom w.view.total))[i]? = some a) :
    (plan.atOwner sites a).flatten.count (site, pid) =
      if site ∈ sites ∧ pid ∈ w.user.pids d ∧ w.view.first ≤ i ∧ i < w.view.stop then 1 else 0 := by
  rw [(plan.delivery sites a).count_eq, demand]
  simp only [in_range_iff d w.view loc]
  split
  · rw [(requests_nodup hs (w.user.pids_nodup d)).count]
    simp_all [mem_requests]
  · simp_all

/-- Realize the two-level modular addition used by the CPU adapter. The
    snapshot is allowed to differ at every issue site and PID. -/
theorem running_sum (xs : List UInt64) (initial : UInt64) :
    xs.foldl (· + ·) initial = initial + CoTangent.pullbackCopy xs := by
  induction xs generalizing initial with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, CoTangent.pullbackCopy_cons, UInt64.add_assoc]

def sumKeys (snapshot : Snapshot) (ks : List Key) : UInt64 :=
  CoTangent.pullbackCopy (ks.map snapshot)

theorem sumKeys_perm {xs ys : List Key} (snapshot : Snapshot) (h : xs.Perm ys) :
    sumKeys snapshot xs = sumKeys snapshot ys := by
  unfold sumKeys CoTangent.pullbackCopy
  apply (h.map snapshot).foldr_eq'
  intro x _ y _ z
  rw [← UInt64.add_assoc, UInt64.add_comm y x, UInt64.add_assoc]

def Plan.increment (plan : Plan d w) (sites : List Nat) (a : Address)
    (snapshot : Snapshot) : UInt64 :=
  ((plan.atOwner sites a).map fun ks => (ks.map snapshot).foldl (· + ·) 0).foldl (· + ·) 0

theorem Plan.increment_eq (plan : Plan d w) (sites : List Nat) (a : Address)
    (snapshot : Snapshot) :
    plan.increment sites a snapshot = sumKeys snapshot (demand d w sites a) := by
  simp only [increment, running_sum, UInt64.zero_add]
  let batches := plan.atOwner sites a
  have h := (plan.delivery sites a).map snapshot
  have flat : (batches.map (List.map snapshot)).flatten.Perm
      ((demand d w sites a).map snapshot) := by
    simpa only [batches, List.map_flatten] using h
  have sum := CoTangent.i64_regroup _ _ flat
  rw [List.map_map] at sum
  exact sum

end LLVOS.Window
