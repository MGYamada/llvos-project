module

public import LLVOS.Protocol.Conformance
public import CoTangent.Laws

@[expose] public section

/-! Independent accounting on observed records. No projected trace is
    generated here. In particular, the inputs to a reduction are joined to
    the actual publication of its source field by logical PID. -/

namespace LLVOS.Protocol.Native

variable {S : FinSystem} {n : Nat}

abbrev Element := Nat × UInt64
abbrev Located := Nat × Element

def valueAt (inputs : Inputs) (site pid : Nat) : UInt64 :=
  (inputs.lookup site pid).getD 0

def entries (t : Trace) (kind : String) (site : Nat) : List Element :=
  t.toList.filterMap fun e => do
    guard (e.kind == kind && e.handle == site)
    let [pid, value] := e.args.toList | none
    return (pid, value.toUInt64)

def located (actual : Fin n → Trace) (kind : String) (site : Nat) : List Located :=
  (List.finRange n).flatMap fun r => (entries (actual r) kind site).map (r.val, ·)

def joins (t : Trace) (ticket : Nat) : List (Nat × Nat) :=
  t.toList.filterMap fun e => do
    guard (e.kind == "join" && e.handle == ticket)
    let [_, _, amount, total] := e.args.toList | none
    return (amount, total)

def joinCounts (actual : Fin n → Trace) (ticket : Nat) : List Nat :=
  (List.finRange n).flatMap fun r => (joins (actual r) ticket).map Prod.fst

def terms (t : Trace) (dest : Nat) : List Element :=
  t.toList.filterMap fun e => do
    guard (e.kind == "term" && e.handle == dest)
    let [_, pid, value, _] := e.args.toList | none
    return (pid, value.toUInt64)

def partials (t : Trace) (dest : Nat) : List UInt64 :=
  t.toList.filterMap fun e => do
    guard (e.kind == "reduce" && e.handle == dest)
    let [_, _, 1, partialSum] := e.args.toList | none
    return partialSum.toUInt64

def partialValues (actual : Fin n → Trace) (dest : Nat) :=
  (List.finRange n).flatMap fun r => partials (actual r) dest

/-- A real edge carries a sender rank and PID. A missing incoming
    neighbor contributes a zero on the receiving rank without a sender. -/
structure Arrival where
  sender : Option (Nat × Nat)
  remote : Bool
  result : Located
  deriving DecidableEq, Repr

def Arrival.source (a : Arrival) : Option Nat := a.sender.map Prod.snd

def arrivals (actual : Fin n → Trace) (ticket : Nat) : List Arrival :=
  (List.finRange n).flatMap fun r =>
    (actual r).toList.filterMap fun e => do
      guard (e.handle == ticket)
      match e.kind, e.args.toList with
      | "boundary", [_, _, dst, 0] => some ⟨none, false, r.val, dst, 0⟩
      | "copy", [_, _, src, dst, v] => some ⟨some (r.val, src), false, r.val, dst, v.toUInt64⟩
      | "received", [_, _, src, dst, peer, 0, 1, v, _] =>
        some ⟨some (peer, src), true, r.val, dst, v.toUInt64⟩
      | _, _ => none

def routed (d : Direct S n) (flow : FinSystem.Port S) (inputs : Inputs) (src : Nat)
    (y : S.Node) : Arrival :=
  let source := flow.source y
  ⟨source.map fun x => (d.rank x, d.index x),
    source.any fun x => d.rank x != d.rank y,
    d.rank y, d.index y, source.elim 0 fun x => valueAt inputs src (d.index x)⟩

def ids (plan : Plan S n) := (S.nodes.list ()).map plan.transport.index

def fiber (plan : Plan S n) (r : Fin n) := (plan.project r).pids.mergeSort

def delivered (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace)
    (ticket src : Nat) (flow : FinSystem.Port S) : Prop :=
  let xs := arrivals actual ticket
  let d := plan.transport
  xs.Perm ((S.nodes.list ()).map (routed d flow inputs src)) ∧
    (located actual "published" ticket).Perm (xs.map Arrival.result) ∧
    (located actual "published" src).Perm ((S.nodes.list ()).map fun x =>
      (d.rank x, d.index x, valueAt inputs src (d.index x))) ∧
    ∀ x ∈ xs, inputs.lookup ticket x.result.2.1 = some x.result.2.2 ∧
      ∀ sender ∈ x.sender, inputs.lookup src sender.2 = some x.result.2.2

def joined (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace)
    (ticket : Nat) (members : Target) : Prop :=
  ∀ r ∈ List.finRange n,
    let published := entries (actual r) "published" ticket
    published.map Prod.fst = (fiber plan r).filter members.includes ∧
    (∀ item ∈ published, inputs.lookup ticket item.1 = some item.2) ∧
    joins (actual r) ticket = [(published.length, ((ids plan).filter members.includes).length)]

/-- Both arguments and the result are complete local PID maps. Check the
    arithmetic directly from observed input publications, including equal inputs. -/
def added (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace)
    (dest left right : Nat) : Prop :=
  ∀ r ∈ List.finRange n,
    let a := entries (actual r) "published" left
    let b := entries (actual r) "published" right
    let c := entries (actual r) "published" dest
    a.map Prod.fst = fiber plan r ∧ b.map Prod.fst = fiber plan r ∧
    c = a.zipWith (fun x y => (x.1, x.2 + y.2)) b ∧
    ∀ x ∈ c, inputs.lookup dest x.1 = some x.2

def reduced (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace)
    (dest src : Nat) (root : S.Node) : Prop :=
  (∀ r ∈ List.finRange n,
    let xs := terms (actual r) dest
    xs = entries (actual r) "published" src ∧
    xs.map Prod.fst = fiber plan r ∧
    (∀ item ∈ xs, inputs.lookup src item.1 = some item.2) ∧
    partials (actual r) dest = [CoTangent.pullbackCopy (xs.map Prod.snd)]) ∧
  located actual "root" dest =
    [(plan.transport.rank root, 0, CoTangent.pullbackCopy (partialValues actual dest))] ∧
  inputs.lookup dest 0 = some (CoTangent.pullbackCopy (partialValues actual dest)) ∧
  plan.transport.index root = 0

def accountsFor (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace) :
    GlobalStep S → Prop
  | .exchange ticket src _ flow => delivered plan inputs actual ticket src flow
  | .world (.join ticket members _) => joined plan inputs actual ticket members
  | .fieldAdd dest a b => added plan inputs actual dest a b
  | .world (.sum dest src root) => reduced plan inputs actual dest src root
  | _ => True

instance (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace) (step : GlobalStep S) :
    Decidable (accountsFor plan inputs actual step) := by
  cases step with
  | world call =>
    cases call with
    | join => unfold accountsFor joined; infer_instance
    | sum => unfold accountsFor reduced; infer_instance
  | fieldAdd => unfold accountsFor added; infer_instance
  | exchange => unfold accountsFor delivered; infer_instance
  | _ => unfold accountsFor; infer_instance

structure Accounted (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace) : Prop where
  steps : ∀ step ∈ plan.steps, accountsFor plan inputs actual step

def checkFields (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace) :
    Except String (PLift (Accounted plan inputs actual)) :=
  if ok : ∀ step ∈ plan.steps, accountsFor plan inputs actual step then .ok ⟨⟨ok⟩⟩
  else .error "exchange deliveries, wait membership, field sums or reduction inputs disagree with the logical fields"

end LLVOS.Protocol.Native
