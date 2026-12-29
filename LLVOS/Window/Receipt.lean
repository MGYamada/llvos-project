module

public import LLVOS.Window.Evidence
public import LLVOS.Window.Conformance

@[expose] public section

/-! Recover the provenance of a partial from the real MPI receive or the
    owner's local addition and the snapshots on its source rank. This
    projection does not consult the subsequent owner writes. -/

namespace LLVOS.Window.Native

open Storage
variable {S : FinSystem} {n : Nat} {d : Protocol.Direct S n} {ops : Array Op}

structure Receipt where
  step : Nat
  handle : Nat
  region : Nat
  source : Nat
  offset : Nat
  count : Nat
  keys : List Key
  amount : UInt64
  deriving DecidableEq

def receipts (actual : Fin n → Trace) (r : Fin n) : List Receipt :=
  let events := actual r
  events.toList.zipIdx.filterMap fun (e, i) => do
    let (fromRank, offset, len, value) ←
      if e.kind == "local-add" then do
        let [offset, len, x] := e.args.toList | none
        pure (r, offset, len, x)
      else do
        guard (e.kind == "recv")
        let [peer, 2, count, owner, offset, len] := e.args.toList | none
        guard (owner == r.val)
        let .isTrue h := Nat.decLt peer n | none
        let src : Fin n := ⟨peer, h⟩
        let data ← events[i+1]?
        guard (data.kind == "data" && data.step == e.step && data.handle == e.handle)
        guard (data.args.size == count)
        -- For FP the modular sum is only a delivery checksum. The ordered
        -- stream comparison checks every leaf, and Accounted checks the tree.
        let checksum := data.args.foldl (fun acc x => acc + x.toUInt64) (0 : UInt64)
        pure (src, offset, len, checksum.toNat)
    let opened ← events.find? (fun x => x.kind == "open" && x.handle == e.handle)
    let region ← opened.args[0]?
    let keys := keysFor ((actual fromRank).toList.filterMap issue?) e.handle
    return ⟨e.step, e.handle, region, fromRank.val, offset, len, keys, value.toUInt64⟩

def receiptOf (d : Protocol.Direct S n) (inputs : Reference.WindowInputs) (r : Fin n)
    (x : Transfer n) : List Receipt :=
  if x.right.group?.isSome && x.target == r then
    let ks := requests x.sites (x.users.localPids d x.source)
    [⟨x.step, x.handle, x.region, x.source.val, x.offset, x.count, ks, sumKeys (valueOf inputs) ks⟩]
  else []

def Receipt.includes (region through offset : Nat) (p : Receipt) : Bool :=
  p.region == region && p.step ≤ through && decide (offset ∈ List.range' p.offset p.count)

def Receipt.deliver (region through offset : Nat) (p : Receipt) : List Key :=
  if p.includes region through offset then p.keys else []

theorem receiptOf_receive (inputs : Reference.WindowInputs) (r : Fin n) (x : Transfer n)
    (region through offset : Nat) :
    ((receiptOf d inputs r x).flatMap (Receipt.deliver region through offset)) =
      Transfer.receive d region through (r.val, offset) x := by
  by_cases add : x.right.group?.isSome = true
  · by_cases owner : x.target = r
    · simp [receiptOf, add, owner, Transfer.receive, Receipt.deliver, Receipt.includes, List.mem_map,
        and_assoc]
      split <;> split <;> simp_all
      omega
    · have ne : x.target.val ≠ r.val := fun h => owner (Fin.ext h)
      simp [receiptOf, add, owner, Transfer.receive, List.mem_map, ne]
  · simp [receiptOf, add, Transfer.receive]

structure Delivered (s : Schedule d ops) (inputs : Reference.WindowInputs)
    (actual : Fin n → Trace) : Prop where
  atRank : ∀ r, receipts actual r = (s.movesAt r).flatMap (receiptOf d inputs r)

def checkDelivery (s : Schedule d ops) (inputs : Reference.WindowInputs)
    (actual : Fin n → Trace) : Except String (PLift (Delivered s inputs actual)) :=
  if ok : ∀ r ∈ List.finRange n,
      receipts actual r = (s.movesAt r).flatMap (receiptOf d inputs r) then
    .ok ⟨⟨fun r => ok r (List.mem_finRange r)⟩⟩
  else .error "a partial differs from its projected source fiber"

variable {s : Schedule d ops} {inputs : Reference.WindowInputs} {actual : Fin n → Trace}

theorem Delivered.keys (h : Delivered s inputs actual) (r : Fin n) (region through offset : Nat) :
    (receipts actual r).flatMap (Receipt.deliver region through offset) =
      s.received region through (r.val, offset) := by
  rw [h.atRank, List.flatMap_assoc]
  exact flatMap_congr fun x _ => receiptOf_receive inputs r x region through offset

theorem Delivered.amount (h : Delivered s inputs actual) (r : Fin n)
    {p : Receipt} (hp : p ∈ receipts actual r) :
    p.amount = sumKeys (valueOf inputs) p.keys := by
  rw [h.atRank] at hp
  obtain ⟨x, _, mem⟩ := List.mem_flatMap.mp hp
  unfold receiptOf at mem
  split at mem
  · obtain rfl := List.mem_singleton.mp mem
    rfl
  · contradiction

structure Verified (s : Schedule d ops) (inputs : Reference.WindowInputs) (domains : Array Nat)
    (actual : Fin n → Trace) : Prop where
  streams : Matches s inputs domains actual
  projection : Aligned s actual
  delivery : Delivered s inputs actual
  coverage : Covers s inputs (decode actual)

/-- Check ordered replay, the projected MPI protocol and the independent
    accounting of owner updates against the source. -/
def verify (s : Schedule d ops) (inputs : Reference.WindowInputs) (domains : Array Nat)
    (actual : Fin n → Trace) : Except String (PLift (Verified s inputs domains actual)) := do
  let streams ← compareRun s inputs domains actual
  let projection ← checkAlignment s actual
  let delivery ← checkDelivery s inputs actual
  let coverage ← checkCoverage s inputs (decode actual)
  return ⟨⟨streams.down, projection.down, delivery.down, coverage.down⟩⟩

/-- The physical updates and the MPI/local partials independently account
    for the same keys, through every prefix of the program. -/
theorem Verified.owner_receipts {domains} (h : Verified s inputs domains actual)
    (r : Fin n) (region through offset : Nat) :
    ((decode actual).keysAt region through (r.val, offset)).Perm
      ((receipts actual r).flatMap (Receipt.deliver region through offset)) := by
  rw [h.delivery.keys]
  exact h.coverage.owner_keys ..

/-- The actual values applied to this address add up to the actual values
    received for it, including the owner's local partials. -/
theorem Verified.owner_sum {domains} (h : Verified s inputs domains actual)
    (r : Fin n) (region through offset : Nat) (integer : IntegerRegion s region) :
    CoTangent.pullbackCopy ((decode actual).deltasAt region through (r.val, offset)) =
      CoTangent.pullbackCopy (((receipts actual r).filter
        (Receipt.includes region through offset)).map Receipt.amount) := by
  rw [h.coverage.delta_keys _ _ _ integer, sumKeys_perm _ (h.owner_receipts r region through offset)]
  exact (sumSelected _ _ _ Receipt.keys (valueOf inputs)
    (fun _ hp _ => h.delivery.amount r hp)).symm

end LLVOS.Window.Native
