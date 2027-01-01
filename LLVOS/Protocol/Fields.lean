module

public import LLVOS.Protocol.Conformance
public import LLVOS.Protocol.FPArithmetic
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
      | "received", [_, _, src, dst, peer, 0, 1, v, _]
      | "received", [_, _, src, dst, peer, 0, 1, v, _, _] =>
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

/-- The field operands must be full local publications of the indicated
    type. The destination carries exactly the PID-wise bit results. -/
def fpMapped (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace)
    (dest left right : Nat) (ty : ScalarType) (op : FieldOp) : Prop :=
  ty ≠ .i64 ∧ plan.ty left = ty ∧ plan.ty right = ty ∧ plan.ty dest = ty ∧
  ∀ r ∈ List.finRange n,
    let a := entries (actual r) "published" left
    let b := entries (actual r) "published" right
    let c := entries (actual r) "published" dest
    a.map Prod.fst = fiber plan r ∧ b.map Prod.fst = fiber plan r ∧
    (∀ x ∈ a, inputs.lookup left x.1 = some x.2 ∧ ty.valid x.2) ∧
    (∀ y ∈ b, inputs.lookup right y.1 = some y.2 ∧ ty.valid y.2) ∧
    c = a.zipWith (fun x y => (x.1, op.eval ty x.2 y.2)) b ∧
    ∀ z ∈ c, inputs.lookup dest z.1 = some z.2 ∧ ty.valid z.2

def fpTerms (t : Trace) (dest : Nat) : List (Nat × Element) :=
  t.toList.filterMap fun e => do
    guard (e.kind == "fp-term" && e.handle == dest)
    let [src, pid, bits] := e.args.toList | none
    return (src, pid, bits.toUInt64)

def fpAdds (t : Trace) (dest : Nat) : List FPAddition :=
  t.toList.filterMap fun e => do
    guard ((e.kind == "fp-add" || e.kind == "max-pair") && e.handle == dest)
    let [stride, left, right, x, y, result] := e.args.toList | none
    return ⟨stride, left, right, x.toUInt64, y.toUInt64, result.toUInt64⟩

def fpContributors (actual : Fin n → Trace) (dest : Nat) : List Element :=
  (List.finRange n).flatMap fun r => (fpTerms (actual r) dest).map Prod.snd

/-- Recover the leaves from actual source publications in increasing
    logical PID order, independently of rank count and placement. -/
def fpByPID (actual : Fin n → Trace) (src : Nat) : List Element :=
  ((List.finRange n).flatMap fun r => entries (actual r) "published" src).mergeSort
    (fun a b => a.1 ≤ b.1)

def fpObserved (actual : Fin n → Trace) (src : Nat) : Array UInt64 :=
  ((fpByPID actual src).map Prod.snd).toArray

/-- Relate the actual receive queue to the right operand of every remote
    addition, independently of matching the two endpoints with each other. -/
structure FPTransfer where
  peer : Nat
  stride : Nat
  left : Nat
  right : Nat
  bits : UInt64
  deriving DecidableEq, Repr

def fpReceipts (t : Trace) (dest : Nat) (ty : ScalarType) : List FPTransfer :=
  (allPairPackets "fp-received" t).filterMap fun (peer, p) =>
    if p.header.dest = dest ∧ p.header.tag = 4 ∧ p.header.count = 1 ∧ p.header.ty = ty then
      some ⟨peer, p.header.stride, p.header.left, p.header.right, p.bits⟩
    else none

def fpOperand (plan : Plan S n) (r : Fin n) (e : FPAddition) : Option FPTransfer :=
  let peer := plan.owner e.right
  if peer = r then none else some ⟨peer.val, e.stride, e.left, e.right, e.y⟩

/-- Each rank takes its leaves from its own published field and performs
    the subsequence of the tree associated with its surviving left PIDs. -/
def fpLocal (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace)
    (dest src : Nat) (ty : ScalarType) (tree : List FPAddition) : Prop :=
  ∀ r ∈ List.finRange n,
    let field := entries (actual r) "published" src
    fpTerms (actual r) dest = field.map (src, ·) ∧
    field.map Prod.fst = fiber plan r ∧
    (∀ x ∈ field, inputs.lookup src x.1 = some x.2 ∧ ty.valid x.2) ∧
    fpAdds (actual r) dest = tree.filter (fun e => plan.owner e.left == r) ∧
    fpReceipts (actual r) dest ty = (fpAdds (actual r) dest).filterMap (fpOperand plan r)

instance (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace)
    (dest src : Nat) (ty : ScalarType) (tree : List FPAddition) :
    Decidable (fpLocal plan inputs actual dest src ty tree) := by
  unfold fpLocal
  infer_instance

def fpReduced (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace)
    (dest src : Nat) (ty : ScalarType) (isMax := false) : Prop :=
  let ordered := fpByPID actual src
  let leaves := (ordered.map Prod.snd).toArray
  let combine := if isMax then maxWord ty else FPOp.eval .add ty
  let tree := fpTree combine leaves
  let root := (S.nodes.list ()).find? fun x => plan.transport.index x == 0
  let result := valueAt inputs dest 0
  (if isMax then True else ty ≠ .i64) ∧ plan.ty src = ty ∧ plan.ty dest = ty ∧
  fpLocal plan inputs actual dest src ty tree ∧
  (S.nodes.list ()).all (fun x => (plan.owner (plan.transport.index x)).val == plan.transport.rank x) ∧
  ordered.map Prod.fst = List.range (ids plan).length ∧
  root.isSome ∧
  Butterfly.reduce combine leaves = some result ∧
  located actual "root" dest = root.toList.map (fun x => (plan.transport.rank x, 0, result)) ∧
  inputs.lookup dest 0 = some result ∧ ty.valid result

/-- Reductions publish a root record on PID zero. A window result is
    recorded in the Window stream at the borrower instead. In both cases
    every destination must agree with the source in the reference run. -/
def replicated (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace)
    (dest src : Nat) (root : S.Node) : Prop :=
  let pid := plan.transport.index root
  let bits := valueAt inputs src pid
  let window := plan.steps.findSome? fun step => match step with
    | .memory (.sum handle id) | .memory (.maximum handle id) => if id == src then some handle else none
    | _ => none
  let correctRoot := match window with
    | none => pid == 0
    | some handle => plan.steps.any fun step => match step with
      | .memory (.borrow id w) => id == handle && w.user == .one pid
      | _ => false
  correctRoot = true ∧ plan.ty dest = plan.ty src ∧
  inputs.lookup src pid = some bits ∧
  located actual "root" src = (if window.isSome then [] else [(plan.transport.rank root, 0, bits)]) ∧
  ∀ r ∈ List.finRange n,
    entries (actual r) "published" dest = (fiber plan r).map (·, bits) ∧
    ∀ pid ∈ fiber plan r, inputs.lookup dest pid = some bits

def accountsFor (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace) :
    GlobalStep S → Prop
  | .exchange ticket src _ flow => delivered plan inputs actual ticket src flow
  | .world (.join ticket members _) => joined plan inputs actual ticket members
  | .fieldAdd dest a b => added plan inputs actual dest a b
  | .fpField dest a b ty op => fpMapped plan inputs actual dest a b ty op
  | .reduceMax dest src ty => fpReduced plan inputs actual dest src ty true
  | .fpReduce dest src ty => fpReduced plan inputs actual dest src ty
  | .world (.broadcast dest src root) => replicated plan inputs actual dest src root
  | .world (.sum dest src root) => reduced plan inputs actual dest src root
  | _ => True

instance (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace) (step : GlobalStep S) :
    Decidable (accountsFor plan inputs actual step) := by
  cases step with
  | world call =>
    cases call with
    | join => unfold accountsFor joined; infer_instance
    | sum => unfold accountsFor reduced; infer_instance
    | broadcast => unfold accountsFor replicated; infer_instance
  | fieldAdd => unfold accountsFor added; infer_instance
  | fpField => unfold accountsFor fpMapped; infer_instance
  | fpReduce | reduceMax => unfold accountsFor fpReduced; infer_instance
  | exchange => unfold accountsFor delivered; infer_instance
  | _ => unfold accountsFor; infer_instance

structure Accounted (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace) : Prop where
  steps : ∀ step ∈ plan.steps, accountsFor plan inputs actual step

def checkFields (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace) :
    Except String (PLift (Accounted plan inputs actual)) :=
  if ok : ∀ step ∈ plan.steps, accountsFor plan inputs actual step then .ok ⟨⟨ok⟩⟩
  else .error "exchange deliveries, wait membership, field arithmetic or reductions disagree with the logical fields"

end LLVOS.Protocol.Native
