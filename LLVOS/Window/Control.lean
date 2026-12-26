module

public import LLVOS.Window.Epoch

@[expose] public section

/-! Window-wide obligations. RMA creation includes ranks with zero
    exposure. A fenced span represents the paired fences for its chunks.
    A domain sync is a rendezvous inside the caller's shared domain. -/

namespace LLVOS.Window

open FinSystem Memory
variable {S : FinSystem} {n : Nat} {d : Protocol.Direct S n} {ops : Array Op}

inductive Phase where
  | expose
  | fenced (owner offset words : Nat)
  | release
  | syncDomain
  | acknowledge (fragments : Nat)
  deriving Repr, DecidableEq, Lean.ToJson

structure Call where
  step : Nat
  resource : Nat
  phase : Phase
  deriving Repr, DecidableEq, Lean.ToJson

structure Obligation where
  call : Call
  amount : Nat
  deriving Repr, DecidableEq, Lean.ToJson

/-- The amount is a local word count at exposure or a local fragment count
    at acknowledgement. It is zero for the other rendezvous. -/
structure Round (n : Nat) where
  call : Call
  amount : Fin n → Nat
  accounted : ∀ k, call.phase = .acknowledge k →
    ((Enumeration.fin n).list () |>.map amount).sum = k

def Round.project (x : Round n) (r : Fin n) : Obligation := ⟨x.call, x.amount r⟩

def Round.sync (step resource : Nat) : Round n :=
  ⟨⟨step, resource, .syncDomain⟩, fun _ => 0, by intros; contradiction⟩

def Epoch.addRows (e : Epoch d) : List (Row S) :=
  e.loans.flatMap fun h => if h.window.right.group?.isSome then h.plan.rows else []

def Row.rank (row : Row S) (d : Protocol.Direct S n) : Fin n := d.placement.node row.shard.owner

def Epoch.owners (e : Epoch d) : List (Fin n) :=
  e.addRows.map fun row => row.rank d

theorem Epoch.descriptor_owners (e : Epoch d) :
    e.owners.map Fin.val = e.addRows.map fun row => row.shard.device := by
  rw [owners, List.map_map]
  apply List.map_congr_left
  intro row hr
  obtain ⟨h, _, mem⟩ := List.mem_flatMap.mp hr
  split at mem
  · exact (h.plan.owner row mem).symm
  · contradiction

theorem Epoch.accounting (e : Epoch d) :
    (((Enumeration.fin n).list ()).map fun r => e.owners.count r).sum = e.addRows.length := by
  rw [Enumeration.count_partition, owners, List.length_map]

def Epoch.ack (e : Epoch d) : Round n where
  call := ⟨e.commit, e.group, .acknowledge e.addRows.length⟩
  amount := fun r => e.owners.count r
  accounted := by
    intro k h
    cases h
    exact e.accounting

def Batch.ordinaryRounds (b : Batch d) : List (Round n) := Id.run do
  if b.window.right.group?.isSome then return []
  let mapped := b.plan.rows.any (·.backend == .importedMapping)
  let exposed := b.plan.rows.filter (·.backend == .mpiWindow)
  let mut rounds := []
  if mapped then rounds := [Round.sync b.opened b.id]
  if !exposed.isEmpty then
    let words := fun r : Fin n =>
      ((exposed.filter (·.shard.device == r.val)).map fun row => row.shard.bytes.length / 8).sum
    rounds := ⟨⟨b.opened, b.id, .expose⟩, words, by intros; contradiction⟩ :: rounds
  for site in b.sites do
    for row in exposed do
      let s := row.shard
      let phase := Phase.fenced s.device (s.bytes.start / 8) (s.bytes.length / 8)
      rounds := ⟨⟨site, b.id, phase⟩, fun _ => 0, by intros; contradiction⟩ :: rounds
    if mapped then rounds := Round.sync site b.id :: rounds
  if !exposed.isEmpty then
    rounds := ⟨⟨b.closed, b.id, .release⟩, fun _ => 0, by intros; contradiction⟩ :: rounds
  if b.window.view.shared then rounds := Round.sync b.closed b.id :: rounds
  return rounds.reverse

def Epoch.rounds (e : Epoch d) : List (Round n) :=
  let shared := e.loans.any fun h => h.window.right.group?.isSome && h.window.view.shared
  let distributed := e.addRows.any (·.backend == .messages)
  e.batches.flatMap Batch.ordinaryRounds ++
    (if shared then [Round.sync e.commit e.group] else []) ++
    (if distributed then [e.ack] else [])

def Schedule.rounds (s : Schedule d ops) : List (Round n) :=
  (s.epochs.flatMap Epoch.rounds).mergeSort (·.call.step ≤ ·.call.step)

def Schedule.controls (s : Schedule d ops) (r : Fin n) :=
  s.rounds.map fun x => x.project r

theorem Schedule.agreement (s : Schedule d ops) (r : Fin n) :
    (s.controls r).map Obligation.call = s.rounds.map Round.call := by
  rw [controls, List.map_map]
  rfl

/-- The per-rank acknowledgement counts are consistent with the number
    of owner rows. Multiplicity of contributions is proved independently. -/
theorem Round.acknowledged (x : Round n) {k : Nat} (h : x.call.phase = .acknowledge k) :
    (((Enumeration.fin n).list ()).map fun r => (x.project r).amount).sum = k :=
  x.accounted k h

end LLVOS.Window
