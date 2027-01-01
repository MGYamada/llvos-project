module

public import LLVOS.Window.Transfer

@[expose] public section

/-! The logical specification reads numeric LLO instructions in source
    order. It knows the PID list and global element index. It has no ranks,
    shards, partial sums, physical addresses or commit schedule. -/

namespace LLVOS.Window

open Storage
variable {S : FinSystem} {n : Nat} {d : Protocol.Direct S n} {ops : Array Op}

def logicalStep (table : Declarations) (ops : Array Op) (pids : List Nat)
    (region i site : Nat) : List Key :=
  match ops[site]? with
  | some (.memory (.add id users _)) =>
    match windowAt table id with
    | some w =>
      if w.view.region = region ∧ w.view.first ≤ i ∧ i < w.view.stop then
        (pids.filter users.includes).map (site, ·)
      else []
    | none => []
  | _ => []

def logicalKeys (ops : Array Op) (pids : List Nat) (region i : Nat) : List Key :=
  (positions ops .access).flatMap (logicalStep (declarations ops) ops pids region i)

def ids (d : Protocol.Direct S n) := (S.nodes.list ()).map d.index

theorem Schedule.logical_step (s : Schedule d ops) {b : Batch d} (hb : b ∈ s.batches)
    (region i : Nat) {site : Nat} (hs : site ∈ b.sites) :
    logicalStep (declarations ops) ops (ids d) region i site =
      if b.window.right.group?.isSome = true ∧ b.window.view.region = region ∧
        b.window.view.first ≤ i ∧ i < b.window.view.stop then
        (b.window.user.pids d).map (site, ·)
      else [] := by
  have matchOp := ((s.valid_batch hb).access hs).2.2
  unfold Handle.matches at matchOp
  split at matchOp
  · next _ _ eq => simp [logicalStep, eq, matchOp.2, CoTangent.Borrow.group?]
  · next _ _ eq => simp [logicalStep, eq, matchOp.2, CoTangent.Borrow.group?]
  · next _ _ eq => simp [logicalStep, eq, matchOp.2, CoTangent.Borrow.group?]
  · next id users v eq =>
      simp [logicalStep, eq, matchOp.1, matchOp.2.1, matchOp.2.2, (s.named b hb).1,
        Target.pids, ids]
  · contradiction

theorem Schedule.commit_bound (s : Schedule d ops) {b : Batch d} (hb : b ∈ s.batches) :
    b.commit < ops.size := by
  obtain ⟨_, _, _, _, h, _⟩ := s.last_close hb
  exact (Array.getElem?_eq_some_iff.mp h).choose

theorem Schedule.logical_batch (s : Schedule d ops) {b : Batch d} (hb : b ∈ s.batches)
    {region total i : Nat} {a : Address} (size : extent (declarations ops) region = some total)
    (loc : (cells (shards d.placement.toHom total))[i]? = some a) :
    b.sites.flatMap (logicalStep (declarations ops) ops (ids d) region i) =
      if visible region ops.size b && b.window.right.group?.isSome then
        demand d b.window b.sites a
      else [] := by
  rw [List.flatMap_def, List.map_congr_left (fun _ hs => s.logical_step hb region i hs),
    ← List.flatMap_def]
  have le := Nat.le_of_lt (s.commit_bound hb)
  by_cases same : b.window.view.region = region
  · have eq := (s.named b hb).2
    rw [same, size] at eq
    have h := Option.some.inj eq
    subst total
    simp only [visible, same, beq_self_eq_true, le, decide_true, Bool.and_true, Bool.true_and,
      true_and, demand, in_range_iff d b.window.view loc, requests]
    by_cases add : b.window.right.group?.isSome = true
    · by_cases inside : b.window.view.first ≤ i ∧ i < b.window.view.stop <;> simp [add, inside]
    · simp [add]
  · simp [visible, same]

/-- Every completed trace has exactly the multiset obtained by scanning
    the source, with the original issue positions and PID multiplicities. -/
theorem Schedule.source_delivery (s : Schedule d ops)
    {region total i : Nat} {a : Address} (size : extent (declarations ops) region = some total)
    (loc : (cells (shards d.placement.toHom total))[i]? = some a) :
    (s.received region ops.size a).Perm (logicalKeys ops (ids d) region i) := by
  refine (s.delivery region ops.size a).trans ?_
  unfold logicalKeys
  refine List.Perm.trans ?_ (s.coverage.flatMap_right _)
  rw [List.flatMap_assoc]
  apply List.Perm.of_eq
  apply flatMap_congr
  intro b hb
  exact (s.logical_batch hb size loc).symm

/-- The additive effect is independent of allocation packing, fiber sizes,
    communication order, overlap and partial-sum grouping for fixed inputs. -/
theorem Schedule.source_value (s : Schedule d ops)
    {region total i : Nat} {a : Address} (size : extent (declarations ops) region = some total)
    (loc : (cells (shards d.placement.toHom total))[i]? = some a)
    (snapshot : Snapshot) (initial : UInt64) :
    s.applyTo (visible region ops.size) a snapshot initial =
      initial + sumKeys snapshot (logicalKeys ops (ids d) region i) := by
  rw [s.owner_value, sumKeys_perm snapshot (s.source_delivery size loc)]

theorem logicalKeys_perm (ops : Array Op) {xs ys : List Nat} (perm : xs.Perm ys)
    (region i : Nat) :
    (logicalKeys ops xs region i).Perm (logicalKeys ops ys region i) := by
  unfold logicalKeys
  induction positions ops .access with
  | nil => exact .nil
  | cons site sites ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    apply List.Perm.append _ ih
    unfold logicalStep
    split
    · split
      · split
        · exact (perm.filter _).map _
        · exact .nil
      · exact .nil
    · exact .nil

/-- Compare two independently checked placements, possibly at different
    world sizes. A rank-dependent argument may change the snapshot and
    therefore requires a separate equality of the inputs. -/
theorem Schedule.placement_invariant {T : FinSystem} {m : Nat} {e : Protocol.Direct T m}
    (s : Schedule d ops) (t : Schedule e ops) (samePids : (ids d).Perm (ids e))
    {region total i : Nat} {a b : Address} (size : extent (declarations ops) region = some total)
    (left : (cells (shards d.placement.toHom total))[i]? = some a)
    (right : (cells (shards e.placement.toHom total))[i]? = some b)
    (snapshot : Snapshot) (initial : UInt64) :
    s.applyTo (visible region ops.size) a snapshot initial =
      t.applyTo (visible region ops.size) b snapshot initial := by
  rw [s.source_value size left, t.source_value size right,
    sumKeys_perm snapshot (logicalKeys_perm ops samePids region i)]

end LLVOS.Window
