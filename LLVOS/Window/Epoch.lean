module

public import LLVOS.Window.Commit

@[expose] public section

/-! An ordinary window ends on close. All additive loans for the same epoch
    survive until the last handle is returned. Indices refer to the full
    source operation array, including non-memory operations. -/

namespace LLVOS.Window

variable {S : FinSystem} {n : Nat} {d : Protocol.Direct S n}

/-- The sites of sum, put or add on this handle, in issue order. -/
structure Handle (d : Protocol.Direct S n) where
  id : Nat
  window : Window
  plan : Plan d window
  opened : Nat
  sites : List Nat
  closed : Nat

def Handle.group (b : Handle d) := b.window.right.group?.getD b.id

def Handle.matches (b : Handle d) : Option Op → Prop
  | some (.memory (.sum id _)) | some (.memory (.maximum id _)) => id = b.id ∧ b.window.right = .read
  | some (.memory (.put id _)) => id = b.id ∧ b.window.right = .write
  | some (.memory (.add id users _)) =>
    id = b.id ∧ users = b.window.user ∧ b.window.right.group?.isSome = true
  | _ => False

instance (b : Handle d) (op : Option Op) : Decidable (b.matches op) := by
  unfold Handle.matches
  split <;> infer_instance

structure Epoch (d : Protocol.Direct S n) where
  group : Nat
  region : Nat
  commit : Nat
  loans : List (Handle d)

/-- A batch is one handle with its actual visibility boundary. -/
structure Batch (d : Protocol.Direct S n) extends Handle d where
  commit : Nat

def Epoch.batches (e : Epoch d) : List (Batch d) :=
  e.loans.map fun b => ⟨b, e.commit⟩

def Batch.Valid (ops : Array Op) (b : Batch d) : Prop :=
  ops[b.opened]? = some (.memory (.borrow b.id b.window)) ∧
  ops[b.closed]? = some (.memory (.close b.id (b.closed == b.commit))) ∧
  b.opened < b.closed ∧ b.closed ≤ b.commit ∧
  (b.window.right.group? = none → b.closed = b.commit) ∧
  b.window.view.stop ≤ b.window.view.total ∧
  b.sites.mergeSort = b.sites ∧
  ∀ i ∈ b.sites, b.opened < i ∧ i < b.closed ∧ b.matches ops[i]?

instance (ops : Array Op) (b : Batch d) : Decidable (b.Valid ops) := by
  unfold Batch.Valid
  infer_instance

def Epoch.Valid (ops : Array Op) (e : Epoch d) : Prop :=
  (∃ b ∈ e.loans, b.closed = e.commit) ∧
  (e.loans.map Handle.id).mergeSort = e.loans.map Handle.id ∧
  ∀ b ∈ e.batches, b.group = e.group ∧ b.window.view.region = e.region ∧ b.Valid ops

instance (ops : Array Op) (e : Epoch d) : Decidable (e.Valid ops) := by
  unfold Epoch.Valid
  infer_instance

/-- Look up declarations by their fresh IR IDs, independently of the epoch
    builder. IDs and instruction positions are distinct namespaces. -/
abbrev Declarations := Array (Option MemoryOp)

def declarations (ops : Array Op) : Declarations :=
  ops.foldl (init := Array.replicate ops.size none) fun table op =>
    match op with
    | .memory (.alloc v) => table.setIfInBounds v.region (some (.alloc v))
    | .memory (.borrow id w) => table.setIfInBounds id (some (.borrow id w))
    | .memory (.lend id w) => table.setIfInBounds id (some (.lend id w))
    | _ => table

/-- Dynamic IDs increase in issue order, even on repeated visits to the
    same source launch. Only the last return publishes an additive group. -/
def kernelGroup (table : Declarations) (id : Nat) (w : Window) : Array (Nat × Window) :=
  match w.right.group? with
  | none => #[(id, w)]
  | some group => table.filterMap fun op => match op with
    | some (.lend key other) =>
      if other.right.group? == some group then some (key, other) else none
    | _ => none

def windowAt (table : Declarations) (id : Nat) : Option Window :=
  match table[id]?.join with
  | some (.borrow _ w) => some w
  | _ => none

def extent (table : Declarations) (region : Nat) : Option Nat :=
  match table[region]?.join with
  | some (.alloc v) => some v.total
  | _ => none

def Batch.named (table : Declarations) (b : Batch d) : Prop :=
  windowAt table b.id = some b.window ∧
  extent table b.window.view.region = some b.window.view.total

instance (table : Declarations) (b : Batch d) : Decidable (b.named table) := by
  unfold Batch.named
  infer_instance

inductive Stage where
  | openWindow | access | closeWindow
  deriving DecidableEq

def stage : Option Op → Option Stage
  | some (.memory (.borrow ..)) => some .openWindow
  | some (.memory (.sum ..)) | some (.memory (.maximum ..)) | some (.memory (.put ..)) | some (.memory (.add ..)) => some .access
  | some (.memory (.close ..)) => some .closeWindow
  | _ => none

def positions (ops : Array Op) (k : Stage) : List Nat :=
  (List.range ops.size).filter fun i => stage ops[i]? == some k

theorem positions_nodup (ops : Array Op) (k : Stage) : (positions ops k).Nodup :=
  List.Pairwise.filter _ List.nodup_range

/-- Independent, compact certificate over instruction indices. No arena
    element, PID product or payload is materialized by this check. -/
structure Schedule (d : Protocol.Direct S n) (ops : Array Op) where
  epochs : List (Epoch d)
  valid : ∀ e ∈ epochs, e.Valid ops
  unique : (epochs.map Epoch.group).Nodup
  named : ∀ b ∈ epochs.flatMap Epoch.batches, b.named (declarations ops)
  opens : ((epochs.flatMap Epoch.batches).map fun b => b.opened).Perm (positions ops .openWindow)
  coverage : ((epochs.flatMap Epoch.batches).flatMap fun b => b.sites).Perm (positions ops .access)
  closes : ((epochs.flatMap Epoch.batches).map fun b => b.closed).Perm (positions ops .closeWindow)

variable {ops : Array Op}

def Schedule.batches (s : Schedule d ops) := s.epochs.flatMap Epoch.batches

def certifyPositions (xs ys : List Nat) (why : String) : Except String (PLift (xs.Perm ys)) :=
  if h : xs.mergeSort = ys then
    .ok ⟨h ▸ (List.mergeSort_perm xs _).symm⟩
  else .error why

def Schedule.check (ops : Array Op) (epochs : List (Epoch d)) : Except String (Schedule d ops) := do
  if hv : ∀ e ∈ epochs, e.Valid ops then
    if hu : (epochs.map Epoch.group).Nodup then
      let bs := epochs.flatMap Epoch.batches
      let o ← certifyPositions (bs.map fun b => b.opened) (positions ops .openWindow) "invalid window opens"
      let a ← certifyPositions (bs.flatMap fun b => b.sites) (positions ops .access) "invalid window accesses"
      let c ← certifyPositions (bs.map fun b => b.closed) (positions ops .closeWindow) "invalid window closes"
      let table := declarations ops
      if hn : ∀ b ∈ bs, b.named table then
        return ⟨epochs, hv, hu, hn, o.down, a.down, c.down⟩
      else throw "window declaration or allocation mismatch"
    else throw "duplicate window epoch"
  else throw "window epoch does not match the program"

theorem Batch.Valid.close_le {b : Batch d} (h : b.Valid ops) : b.closed ≤ b.commit :=
  h.2.2.2.1

theorem Batch.Valid.access {b : Batch d} (h : b.Valid ops) {i : Nat} (hi : i ∈ b.sites) :
    b.opened < i ∧ i < b.closed ∧ b.matches ops[i]? := by
  obtain ⟨_, _, _, _, _, _, _, valid⟩ := h
  exact valid i hi

theorem Schedule.valid_batch (s : Schedule d ops) {b : Batch d} (hb : b ∈ s.batches) :
    b.Valid ops := by
  obtain ⟨e, he, h⟩ := List.mem_flatMap.mp hb
  exact ((s.valid e he).2.2 b h).2.2

theorem Schedule.sites_nodup (s : Schedule d ops) :
    (s.batches.flatMap fun b => b.sites).Nodup :=
  s.coverage.nodup_iff.mpr (positions_nodup ..)

theorem same_of_nodup_map {α β : Type} {xs : List α} {f : α → β} {x y : α}
    (nd : (xs.map f).Nodup) (hx : x ∈ xs) (hy : y ∈ xs) (eq : f x = f y) : x = y := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
  have bound : i < (xs.map f).length := by
    rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp hi).choose
  have ij := (nd.getElem?_inj (j := j) bound).mp (by simp [hi, hj, eq])
  subst j
  exact Option.some.inj (hi.symm.trans hj)

theorem Epoch.commit_of_mem (e : Epoch d) {b : Batch d} (hb : b ∈ e.batches) :
    b.commit = e.commit := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
  rfl

theorem Schedule.same_epoch (s : Schedule d ops) {b c : Batch d}
    (hb : b ∈ s.batches) (hc : c ∈ s.batches) (h : b.group = c.group) :
    b.commit = c.commit ∧ b.window.view.region = c.window.view.region := by
  obtain ⟨e, he, be⟩ := List.mem_flatMap.mp hb
  obtain ⟨f, hf, cf⟩ := List.mem_flatMap.mp hc
  obtain ⟨bg, br, _⟩ := (s.valid e he).2.2 b be
  obtain ⟨cg, cr, _⟩ := (s.valid f hf).2.2 c cf
  have eq := same_of_nodup_map s.unique he hf (bg.symm.trans (h.trans cg))
  subst f
  exact ⟨(e.commit_of_mem be).trans (e.commit_of_mem cf).symm, br.trans cr.symm⟩

/-- Every delayed batch becomes visible at an actual final close in the
    same epoch. No earlier close in the epoch carries the commit flag. -/
theorem Schedule.last_close (s : Schedule d ops) {b : Batch d} (hb : b ∈ s.batches) :
    ∃ last ∈ s.batches, last.group = b.group ∧ last.closed = b.commit ∧
      ops[b.commit]? = some (.memory (.close last.id true)) ∧
      ∀ c ∈ s.batches, c.group = b.group → c.closed ≤ b.commit := by
  obtain ⟨e, he, be⟩ := List.mem_flatMap.mp hb
  obtain ⟨l, hl, hc⟩ := (s.valid e he).1
  let bl : Batch d := ⟨l, e.commit⟩
  have mem : bl ∈ e.batches := List.mem_map.mpr ⟨l, hl, rfl⟩
  have sub : bl ∈ s.batches := List.mem_flatMap.mpr ⟨e, he, mem⟩
  obtain ⟨lg, _, hv⟩ := (s.valid e he).2.2 bl mem
  have done : bl.closed = bl.commit := hc
  have eq : bl.commit = b.commit := (e.commit_of_mem be).symm
  refine ⟨bl, sub, lg.trans ((s.valid e he).2.2 b be).1.symm, done.trans eq, ?_, ?_⟩
  · have h := hv.2.1
    simpa only [done, eq, beq_self_eq_true] using h
  · intro c cm cg
    rw [← (s.same_epoch cm hb cg).1]
    exact (s.valid_batch cm).close_le

theorem Schedule.source (s : Schedule d ops) {i id : Nat} {users : Target} {v : Arg}
    (src : ops[i]? = some (.memory (.add id users v))) :
    ∃ b ∈ s.batches, i ∈ b.sites ∧ b.id = id ∧ b.window.user = users ∧
      b.window.right.group?.isSome = true ∧ b.opened < i ∧ i < b.closed := by
  have incl : i ∈ positions ops .access :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (Array.getElem?_eq_some_iff.mp src).choose,
      by simp [src, stage]⟩
  obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp (s.coverage.mem_iff.mpr incl)
  obtain ⟨lo, high, matchOp⟩ := (s.valid_batch hb).access hi
  rw [src, Handle.matches] at matchOp
  exact ⟨b, hb, hi, matchOp.1.symm, matchOp.2.1.symm, matchOp.2.2, lo, high⟩

open Storage

/-- A selector can restrict the observation to an allocation, epoch or
    prefix of the execution. A read or write never contributes a summand. -/
def Batch.applied (b : Batch d) (select : Batch d → Bool) (a : Address) : List Key :=
  if select b && b.window.right.group?.isSome then
    (b.plan.atOwner b.sites a).flatten
  else []

def Schedule.appliedAt (s : Schedule d ops) (select : Batch d → Bool) (a : Address) :=
  s.batches.flatMap fun b => b.applied select a

theorem Batch.applied_mem {b : Batch d} {select : Batch d → Bool} {a : Address} {site pid : Nat}
    (h : (site, pid) ∈ b.applied select a) :
    site ∈ b.sites ∧ pid ∈ b.window.user.pids d ∧ a ∈ rangeAt d b.window.view ∧
      select b = true ∧ b.window.right.group?.isSome = true := by
  unfold applied at h
  split at h
  · next ok =>
      rw [(b.plan.delivery b.sites a).mem_iff, demand] at h
      split at h
      · next ha =>
          exact ⟨(mem_requests.mp h).1, (mem_requests.mp h).2, ha, Bool.and_eq_true_iff.mp ok⟩
      · contradiction
  · contradiction

/-- Isolate a key by its issue site, including when other windows touch
    the very same physical word. The selector need not be injective. -/
theorem Schedule.isolate (s : Schedule d ops) {b : Batch d} (hb : b ∈ s.batches)
    {site : Nat} (hs : site ∈ b.sites) (select : Batch d → Bool) (a : Address) (pid : Nat) :
    (s.appliedAt select a).count (site, pid) = (b.applied select a).count (site, pid) := by
  obtain ⟨xs, ys, eq⟩ := List.mem_iff_append.mp hb
  have perm : s.batches.Perm (b :: (xs ++ ys)) := eq ▸ List.perm_middle
  have nd := (perm.flatMap_right fun c => c.sites).nodup_iff.mp s.sites_nodup
  rw [List.flatMap_cons] at nd
  have ne := (List.nodup_append.mp nd).2.2 site hs
  unfold appliedAt
  rw [(perm.flatMap_right fun c => c.applied select a).count_eq, List.flatMap_cons, List.count_append]
  suffices (site, pid) ∉ (xs ++ ys).flatMap (fun c => c.applied select a) by
    rw [List.count_eq_zero_of_not_mem this, Nat.add_zero]
  intro h
  obtain ⟨c, hc, hc'⟩ := List.mem_flatMap.mp h
  exact ne site (List.mem_flatMap.mpr ⟨c, hc, (Batch.applied_mem hc').1⟩) rfl

theorem Schedule.exactly_once (s : Schedule d ops) {b : Batch d} (hb : b ∈ s.batches)
    {site : Nat} (hs : site ∈ b.sites) (select : Batch d → Bool) (pid : Nat)
    {i : Nat} {a : Address}
    (loc : (cells (shards d.placement.toHom b.window.view.total))[i]? = some a) :
    (s.appliedAt select a).count (site, pid) =
      if select b = true ∧ b.window.right.group?.isSome = true ∧ pid ∈ b.window.user.pids d ∧
        b.window.view.first ≤ i ∧ i < b.window.view.stop then 1 else 0 := by
  have nd : b.sites.Nodup := (List.pairwise_flatMap.mp s.sites_nodup).1 b hb
  rw [s.isolate hb hs, Batch.applied]
  split
  · next h =>
      rw [b.plan.exactly_once nd site pid loc]
      simp [hs, (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2]
  · next h =>
      simp only [Bool.and_eq_true_iff] at h
      simp [h, ← and_assoc]

def visible (region through : Nat) (b : Batch d) : Bool :=
  b.window.view.region == region && b.commit ≤ through

/-- No phantom deliveries, even at an arbitrary rank and offset. The
    address has a logical preimage in the slice of a real add instruction. -/
theorem Schedule.provenance (s : Schedule d ops) {select : Batch d → Bool}
    {site pid : Nat} {a : Address} (h : (site, pid) ∈ s.appliedAt select a) :
    ∃ b ∈ s.batches, site ∈ b.sites ∧ select b = true ∧
      b.window.right.group?.isSome = true ∧ pid ∈ b.window.user.pids d ∧
      (∃ v, ops[site]? = some (.memory (.add b.id b.window.user v))) ∧
      ∃ i, (cells (shards d.placement.toHom b.window.view.total))[i]? = some a ∧
        b.window.view.first ≤ i ∧ i < b.window.view.stop := by
  obtain ⟨b, hb, ha⟩ := List.mem_flatMap.mp h
  obtain ⟨hs, hp, hr, sel, add⟩ := Batch.applied_mem ha
  obtain ⟨i, loc⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_drop (List.mem_of_mem_take hr))
  refine ⟨b, hb, hs, sel, add, hp, ?_, i, loc, (in_range_iff d _ loc).mp hr⟩
  have matchOp := ((s.valid_batch hb).access hs).2.2
  unfold Handle.matches at matchOp
  split at matchOp
  · rw [matchOp.2] at add; contradiction
  · rw [matchOp.2] at add; contradiction
  · rw [matchOp.2] at add; contradiction
  · next id users v eq => exact ⟨v, by rw [eq, matchOp.1, matchOp.2.1]⟩
  · contradiction

theorem Schedule.no_duplicates (s : Schedule d ops) (select : Batch d → Bool) (a : Address) :
    (s.appliedAt select a).Nodup := by
  apply List.nodup_iff_count.mpr
  rintro ⟨site, pid⟩
  by_cases h : (site, pid) ∈ s.appliedAt select a
  · obtain ⟨b, hb, hs, _, _, _, _, _, loc, _⟩ := s.provenance h
    rw [s.exactly_once hb hs _ _ loc]
    split <;> decide
  · rw [List.count_eq_zero_of_not_mem h]; decide

/-- The additive part of the state change, with a separately supplied
    initial word. A selector may, for instance, pick one commit at a time. -/
def Schedule.applyTo (s : Schedule d ops) (select : Batch d → Bool) (a : Address)
    (snapshot : Snapshot) (initial : UInt64) : UInt64 :=
  (s.batches.map fun b =>
    if select b && b.window.right.group?.isSome then
      b.plan.increment b.sites a snapshot else 0).foldl (· + ·) initial

def Schedule.requested (s : Schedule d ops) (select : Batch d → Bool) (a : Address) : List Key :=
  s.batches.flatMap fun b =>
    if select b && b.window.right.group?.isSome then demand d b.window b.sites a else []

theorem Schedule.applyTo_eq (s : Schedule d ops) (select : Batch d → Bool) (a : Address)
    (snapshot : Snapshot) (initial : UInt64) :
    s.applyTo select a snapshot initial =
      initial + sumKeys snapshot (s.requested select a) := by
  unfold applyTo requested
  rw [running_sum]
  congr 1
  induction s.batches with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, CoTangent.pullbackCopy_cons, List.flatMap_cons, ih]
    simp only [Plan.increment_eq, sumKeys, List.map_append, CoTangent.pullbackCopy_append]
    split <;> rfl

end LLVOS.Window
