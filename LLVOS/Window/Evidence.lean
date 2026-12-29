module

public import LLVOS.Window.Replay

@[expose] public section

/-! An independent certificate for the additive part of an observed run.
    Recover keys from actual snapshots and physical applications. No
    predicted event stream is used to build this multiset or its sums. -/

namespace LLVOS.Window.Native

open Storage
attribute [local instance] lexOrd
variable {S : FinSystem} {n : Nat} {d : Protocol.Direct S n} {ops : Array Op}

structure Issue where
  handle : Nat
  key : Key
  value : UInt64

structure Stamp where
  step : Nat
  handle : Nat
  region : Nat
  address : Address
  deriving DecidableEq, Ord

structure Update where
  stamp : Stamp
  prior : UInt64
  delta : UInt64
  result : UInt64

structure Observations where
  issues : List Issue
  updates : List Update

def issue? (e : Event) : Option Issue := do
  guard (e.kind == "snapshot")
  let [pid, x, _] := e.args.toList | none
  return ⟨e.handle, (e.step, pid), x.toUInt64⟩

def decode (actual : Fin n → Trace) : Observations :=
  let rs := List.finRange n
  let issues := rs.flatMap fun r => (actual r).toList.filterMap issue?
  let updates := rs.flatMap fun r => (actual r).toList.filterMap fun e => do
    guard (e.kind == "apply")
    let [region, offset, old, inc, new] := e.args.toList | none
    return Update.mk ⟨e.step, e.handle, region, r.val, offset⟩
      old.toUInt64 inc.toUInt64 new.toUInt64
  ⟨issues, updates⟩

def keysFor (xs : List Issue) (id : Nat) : List Key :=
  xs.filterMap fun x => if x.handle == id then some x.key else none

def Observations.keys (o : Observations) := keysFor o.issues

def Stamp.atOwner (region through : Nat) (a : Address) (t : Stamp) : Bool :=
  t.region == region && t.step ≤ through && t.address == a

/-- Join each actual owner update to its original issues by handle. A
    duplicate update would repeat every one of those keys. -/
def Observations.keysAt (o : Observations) (region through : Nat) (a : Address) : List Key :=
  (o.updates.map Update.stamp).flatMap fun t =>
    if t.atOwner region through a then o.keys t.handle else []

def Observations.deltasAt (o : Observations) (region through : Nat) (a : Address) : List UInt64 :=
  (o.updates.filter fun u => u.stamp.atOwner region through a).map Update.delta

def expectedStamps (b : Batch d) : List Stamp :=
  if b.window.right.group?.isSome then
    (rangeAt d b.window.view).map fun a => ⟨b.commit, b.id, b.window.view.region, a⟩
  else []

def valueOf (inputs : Reference.WindowInputs) : Snapshot :=
  fun key => inputs.snapshots.getD key 0

def increment (o : Observations) (inputs : Reference.WindowInputs) (b : Batch d) : UInt64 :=
  if b.window.view.ty.isFloat then orderedDelta inputs b
  else sumKeys (valueOf inputs) (o.keys b.id)

structure Accounted (o : Observations) (inputs : Reference.WindowInputs) (b : Batch d) : Prop where
  issues : (o.keys b.id).Perm (requests b.sites (b.window.user.pids d))
  arithmetic : ∀ u ∈ o.updates, u.stamp.handle = b.id →
    u.delta = increment o inputs b ∧
      u.result = Reference.applyDelta b.window.view.ty b.sites.isEmpty u.prior u.delta

def additiveIds (s : Schedule d ops) : List Nat :=
  s.batches.filterMap fun b => if b.window.right.group?.isSome then some b.id else none

structure Covers (s : Schedule d ops) (inputs : Reference.WindowInputs) (o : Observations) : Prop where
  values : ∀ x ∈ o.issues, x.handle ∈ additiveIds s ∧ inputs.snapshots[x.key]? = some x.value
  stamps : (o.updates.map Update.stamp).Perm (s.batches.flatMap expectedStamps)
  batches : ∀ b ∈ s.batches, b.window.right.group?.isSome = true → Accounted o inputs b

def certifyPermutation {α : Type} [DecidableEq α] [Ord α] (xs ys : List α) (why : String) :
    Except String (PLift (xs.Perm ys)) :=
  let le := fun x y : α => compare x y != .gt
  if ok : xs.mergeSort le = ys.mergeSort le then
    .ok ⟨(List.mergeSort_perm xs le).symm.trans (ok.symm ▸ List.mergeSort_perm ys le)⟩
  else .error why

def checkBatches (o : Observations) (inputs : Reference.WindowInputs)
    (bs : List (Batch d)) : Except String (PLift (∀ b ∈ bs,
      b.window.right.group?.isSome = true → Accounted o inputs b)) :=
  match bs with
  | [] => .ok ⟨by simp⟩
  | b :: bs => do
    let tail ← checkBatches o inputs bs
    if add : b.window.right.group?.isSome = true then
      let ks ← certifyPermutation (o.keys b.id) (requests b.sites (b.window.user.pids d))
        s!"window {b.id} has missing or extra snapshots"
      let delta := increment o inputs b
      if good : ∀ u ∈ o.updates, u.stamp.handle = b.id →
          u.delta = delta ∧
            u.result = Reference.applyDelta b.window.view.ty b.sites.isEmpty u.prior u.delta then
        return ⟨by
          intro c hc h
          rcases List.mem_cons.mp hc with rfl | hc
          · exact ⟨ks.down, good⟩
          · exact tail.down c hc h⟩
      else throw s!"window {b.id} has a wrong owner sum"
    else
      return ⟨by
        intro c hc h
        rcases List.mem_cons.mp hc with rfl | hc
        · contradiction
        · exact tail.down c hc h⟩

def checkCoverage (s : Schedule d ops) (inputs : Reference.WindowInputs) (o : Observations) :
    Except String (PLift (Covers s inputs o)) := do
  let ids := additiveIds s
  if values : ∀ x ∈ o.issues, x.handle ∈ ids ∧ inputs.snapshots[x.key]? = some x.value then
    let stamps ← certifyPermutation (o.updates.map Update.stamp) (s.batches.flatMap expectedStamps)
      "owner update multiset differs from the committed slices"
    let batches ← checkBatches o inputs s.batches
    return ⟨⟨values, stamps.down, batches.down⟩⟩
  else throw "snapshot has the wrong handle or value"

variable {s : Schedule d ops} {o : Observations} {inputs : Reference.WindowInputs}

def IntegerRegion (s : Schedule d ops) (region : Nat) : Prop :=
  ∀ b ∈ s.batches, b.window.view.region = region → b.window.view.ty = .i64

/-- The arithmetic of a floating owner update uses the logical tree. An
    empty loan is an exact copy, even for a signaling NaN or signed zero. -/
theorem Covers.floating_update (h : Covers s inputs o) {b : Batch d}
    (hb : b ∈ s.batches) (add : b.window.right.group?.isSome = true)
    (fp : b.window.view.ty.isFloat = true) {u : Update}
    (hu : u ∈ o.updates) (id : u.stamp.handle = b.id) :
    u.delta = orderedDelta inputs b ∧
      u.result = if b.sites.isEmpty then u.prior else FieldOp.add.eval b.window.view.ty u.prior u.delta := by
  simpa [increment, Reference.applyDelta, fp] using (h.batches b hb add).arithmetic u hu id

/-- Different rank counts and different assignments to ranks preserve a
    floating update when the prior bits and the ordered source snapshots
    agree. The proof never assumes associativity of floating addition. -/
theorem Covers.floating_placement {T : FinSystem} {m : Nat} {e : Protocol.Direct T m}
    {s' : Schedule e ops} {o' : Observations} {inputs' : Reference.WindowInputs}
    (h : Covers s inputs o) (h' : Covers s' inputs' o')
    {b : Batch d} {b' : Batch e} (hb : b ∈ s.batches) (hb' : b' ∈ s'.batches)
    (add : b.window.right.group?.isSome = true) (add' : b'.window.right.group?.isSome = true)
    (fp : b.window.view.ty.isFloat = true) (ty : b.window.view.ty = b'.window.view.ty)
    (sites : b.sites = b'.sites) (pids : b.window.user.pids d = b'.window.user.pids e)
    (bits : ∀ key ∈ requests b.sites (b.window.user.pids d), valueOf inputs key = valueOf inputs' key)
    {u v : Update} (hu : u ∈ o.updates) (hv : v ∈ o'.updates)
    (id : u.stamp.handle = b.id) (id' : v.stamp.handle = b'.id) (old : u.prior = v.prior) :
    u.delta = v.delta ∧ u.result = v.result := by
  obtain ⟨du, ru⟩ := h.floating_update hb add fp hu id
  obtain ⟨dv, rv⟩ := h'.floating_update hb' add' (ty ▸ fp) hv id'
  have same : leaves inputs b.sites (b.window.user.pids d) =
      leaves inputs' b'.sites (b'.window.user.pids e) := by
    rw [← sites, ← pids]
    unfold leaves
    exact congrArg List.toArray (List.map_congr_left bits)
  have delta : u.delta = v.delta := by
    rw [du, dv]
    unfold orderedDelta
    rw [same, ty]
  exact ⟨delta, by rw [ru, rv, sites, ty, old, delta]⟩

theorem Covers.update (h : Covers s inputs o) {u : Update} (hu : u ∈ o.updates)
    (integer : IntegerRegion s u.stamp.region) :
    u.delta = sumKeys (valueOf inputs) (o.keys u.stamp.handle) ∧ u.result = u.prior + u.delta := by
  have mem := h.stamps.mem_iff.mp (List.mem_map.mpr ⟨u, hu, rfl⟩)
  obtain ⟨b, hb, ht⟩ := List.mem_flatMap.mp mem
  unfold expectedStamps at ht
  split at ht
  · next add =>
      obtain ⟨_, _, eq⟩ := List.mem_map.mp ht
      have id := congrArg Stamp.handle eq.symm
      change u.stamp.handle = b.id at id
      have ty := integer b hb (congrArg Stamp.region eq)
      rw [id]
      simpa [increment, ty, ScalarType.isFloat, Reference.applyDelta] using
        (h.batches b hb add).arithmetic u hu id
  · contradiction

private theorem permuteGroups {α β : Type} {f g : α → List β} {xs : List α}
    (h : ∀ x ∈ xs, (f x).Perm (g x)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact (h x (by simp)).append (ih fun y hy => h y (by simp [hy]))

/-- At any prefix, including before the final close, the observed keys are
    precisely the ones delivered by the certified owner projection. -/
theorem Covers.owner_keys (h : Covers s inputs o) (region through : Nat) (a : Address) :
    (o.keysAt region through a).Perm (s.received region through a) := by
  unfold Observations.keysAt
  refine (h.stamps.flatMap_right _).trans ?_
  rw [List.flatMap_assoc]
  refine List.Perm.trans ?_ (s.delivery region through a).symm
  unfold Schedule.requested
  apply permuteGroups
  intro b hb
  by_cases add : b.window.right.group?.isSome = true
  · simp only [expectedStamps, add, ite_true, List.flatMap_map,
      Stamp.atOwner, Bool.and_true, visible]
    by_cases vis : (b.window.view.region == region && b.commit ≤ through) = true
    · simp only [vis, Bool.true_and, beq_iff_eq, ite_true, demand]
      have nd : (rangeAt d b.window.view).Nodup :=
        (List.take_sublist ..).nodup ((List.drop_sublist ..).nodup (shards_nodup ..))
      rw [once_at _ _ _ nd]
      split
      · exact (h.batches b hb add).issues
      · exact .nil
    · simp [Bool.eq_false_iff.mpr vis]
  · simp [expectedStamps, add]

theorem Covers.exactly_once (h : Covers s inputs o) {b : Batch d} (hb : b ∈ s.batches)
    {site : Nat} (hs : site ∈ b.sites) (region through pid : Nat)
    {i : Nat} {a : Address}
    (loc : (cells (shards d.placement.toHom b.window.view.total))[i]? = some a) :
    (o.keysAt region through a).count (site, pid) =
      if b.window.view.region = region ∧ b.commit ≤ through ∧ b.window.right.group?.isSome = true ∧
        pid ∈ b.window.user.pids d ∧ b.window.view.first ≤ i ∧ i < b.window.view.stop then 1 else 0 := by
  rw [(h.owner_keys region through a).count_eq, (s.replay region through a).count_eq,
    s.exactly_once hb hs _ _ loc]
  simp [visible, and_assoc]

theorem Covers.source_keys (h : Covers s inputs o)
    {region total i : Nat} {a : Address} (size : extent (declarations ops) region = some total)
    (loc : (cells (shards d.placement.toHom total))[i]? = some a) :
    (o.keysAt region ops.size a).Perm (logicalKeys ops (ids d) region i) :=
  (h.owner_keys ..).trans (s.source_delivery size loc)

theorem sumSelected {α : Type} (xs : List α) (keep : α → Bool) (amount : α → UInt64)
    (keys : α → List Key) (snapshot : Snapshot)
    (valid : ∀ x ∈ xs, keep x = true → amount x = sumKeys snapshot (keys x)) :
    CoTangent.pullbackCopy ((xs.filter keep).map amount) =
      sumKeys snapshot (xs.flatMap fun x => if keep x then keys x else []) := by
  induction xs with
  | nil => rfl
  | cons u rest ih =>
    have tail := ih fun v hv => valid v (List.mem_cons_of_mem u hv)
    simp only [List.filter_cons, List.flatMap_cons]
    split
    · rw [List.map_cons, CoTangent.pullbackCopy_cons, tail, valid u (by simp) (by assumption)]
      simp only [sumKeys, List.map_append, CoTangent.pullbackCopy_append]
    · simpa using tail

/-- Sum the recorded deltas themselves. This concerns the additive effect
    only. A subsequent ordinary write may replace the resulting word. -/
theorem Covers.delta_keys (h : Covers s inputs o) (region through : Nat) (a : Address)
    (integer : IntegerRegion s region) :
    CoTangent.pullbackCopy (o.deltasAt region through a) =
      sumKeys (valueOf inputs) (o.keysAt region through a) := by
  unfold Observations.deltasAt Observations.keysAt
  rw [List.flatMap_map]
  exact sumSelected o.updates (fun u => u.stamp.atOwner region through a) Update.delta
    (fun u => o.keys u.stamp.handle) (valueOf inputs) (by
      intro u hu keep
      have eq : u.stamp.region = region := by
        simp only [Stamp.atOwner, Bool.and_eq_true, beq_iff_eq] at keep
        exact keep.1.1
      exact (h.update hu (eq.symm ▸ integer)).1)

theorem Covers.source_delta (h : Covers s inputs o)
    {region total i : Nat} {a : Address} (size : extent (declarations ops) region = some total)
    (integer : IntegerRegion s region)
    (loc : (cells (shards d.placement.toHom total))[i]? = some a) :
    CoTangent.pullbackCopy (o.deltasAt region ops.size a) =
      sumKeys (valueOf inputs) (logicalKeys ops (ids d) region i) := by
  rw [h.delta_keys _ _ _ integer, sumKeys_perm _ (h.source_keys size loc)]

end LLVOS.Window.Native
