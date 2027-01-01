module

public import LLVOS.Protocol
public import LLVOS.Reference
public import LLVOS.RankTrace

public section

/-! Interpret projected steps as observations of the CPU adapter. The
    independent sequential reference supplies all field values. A receipt
    becomes observable at its ticket's wait, regardless of background MPI
    progress. No receive buffer is inspected at post time. -/

namespace LLVOS.Protocol.Native

export LLVOS.RankTrace (Trace)
abbrev Inputs := Reference.ProtocolInputs
abbrev Record := RankTrace.Event

variable {S : FinSystem} {n : Nat}

@[expose] def memoryKey : MemoryOp → Nat × Nat
  | .alloc v => (v.region, 0)
  | .launch id .. => (id, 1)
  | .startRead id .. => (id, 11)
  | .stencil id .. => (id, 12)
  | .finishRead id .. => (id, 13)
  | .lend id .. => (id, 14)
  | .dispatch id .. => (id, 15)
  | .reclaim id .. => (id, 16)
  | .awaitTask id => (id, 2)
  | .borrow id _ => (id, 3)
  | .sum id _ | .maximum id _ => (id, 4)
  | .put id _ => (id, 5)
  | .add id .. => (id, 6)
  | .close id _ => (id, 7)
  | .free id => (id, 8)
  | .shardSum v _ => (v.region, 9)
  | .shardFill v _ => (v.region, 10)

private def value (inputs : Inputs) (site pid : Nat) : Except String Nat := do
  let some v := inputs.lookup site pid | throw s!"missing field {site} for PID {pid}"
  return v.toNat

private structure Pending where
  issued : Nat
  count : Nat
  receipts : Array (Array Nat)

private def issue (inputs : Inputs) (step ticket src : Nat) (dir : Direction) (ty : ScalarType)
    (rows : List Channel) (events : Trace) : Except String (Trace × Pending) := do
  -- Integer captures retain the old layout. The type follows the complete
  -- event, including the issue index of a potentially out-of-order receipt.
  let typed := fun (a : Array Nat) => if ty == .i64 then a else a.push ty.code
  let mut out := events.push ⟨"exchange", step, ticket, typed #[src, dir.code, rows.length]⟩
  let mut receipts := #[]
  let mut count := 0
  for c in rows do
    if c.source.isNone then
      out := out.push ⟨"boundary", step, ticket, #[src, dir.code, c.pid, 0]⟩
    else if c.recvRank.isNone then
      let some fromPid := c.source | throw "missing copy source"
      out := out.push ⟨"copy", step, ticket,
        #[src, dir.code, fromPid, c.pid, ← value inputs src fromPid]⟩
    if c.destination.isNone then
      out := out.push ⟨"no-send", step, ticket, #[src, dir.code, c.pid]⟩
  for c in (rows.filter (·.recvRank.isSome)).mergeSort (·.source.getD 0 ≤ ·.source.getD 0) do
    let some peer := c.recvRank | throw "missing receive peer"
    let some fromPid := c.source | throw "missing receive source"
    let header := #[src, dir.code, fromPid, c.pid, peer, 0, 1]
    out := out.push ⟨"irecv", step, ticket, typed header⟩
    receipts := receipts.push (typed (header ++ #[← value inputs ticket c.pid, step]))
    count := count + 1
  for c in (rows.filter (·.sendRank.isSome)).mergeSort (·.pid ≤ ·.pid) do
    let some peer := c.sendRank | throw "missing send peer"
    let some toPid := c.destination | throw "missing send destination"
    out := out.push ⟨"isend", step, ticket,
      typed #[src, dir.code, c.pid, toPid, peer, 0, 1, ← value inputs src c.pid]⟩
    count := count + 1
  return (out, ⟨step, count, receipts⟩)

private def partialAt (xs : Array UInt64) (stride pid : Nat) : Except String Nat := do
  let some v := xs[pid / stride]? | throw s!"missing partial for PID {pid} at stride {stride}"
  return v.toNat

/-- A row holds just the surviving partials, in logical order. Advancing
    once per stage performs one addition per internal node. Only pairs
    involving this rank give rise to observations. -/
private def pairwise (inputs : Inputs) (projection : Projection) (pids : List Nat)
    (rank step dest src : Nat) (ty : ScalarType) (isMax : Bool) (events : Trace) : Except String Trace := do
  let some initial := inputs.fields[src]? | throw s!"missing reduction input {src}"
  unless projection.rounds.size == Butterfly.height initial.size do
    throw "incorrect number of pairwise reduction stages"
  let mut row := initial
  let mut stride := 1
  let mut out := events
  if isMax then out := out.push ⟨"max-begin", step, dest, #[src, ty.code]⟩
  for pid in pids do
    out := out.push ⟨"fp-term", step, dest, #[src, pid, ← value inputs src pid]⟩
  for pairs in projection.rounds do
    let recv := pairs.filter fun p => p.leftRank == rank && p.rightRank != rank
    let send := pairs.filter fun p => p.leftRank != rank && p.rightRank == rank
    let requests := recv.size + send.size
    out := out.push ⟨"fp-stage", step, dest,
      #[src, ty.code, stride, recv.size, send.size, pairs.size - requests]⟩
    for p in recv, j in [:recv.size] do
      out := out.push ⟨"fp-irecv", step, dest,
        #[stride, p.left, p.right, p.rightRank, 4, 1, ty.code, j]⟩
    for p in send, j in [:send.size] do
      out := out.push ⟨"fp-isend", step, dest,
        #[stride, p.left, p.right, p.leftRank, 4, 1, ty.code, recv.size + j,
          ← partialAt row stride p.right]⟩
    if requests != 0 then
      out := out.push ⟨"fp-completed", step, dest, #[stride, requests]⟩
      for p in recv, j in [:recv.size] do
        out := out.push ⟨"fp-received", step, dest,
          #[stride, p.left, p.right, p.rightRank, 4, 1, ty.code, j, ← partialAt row stride p.right]⟩
    let next := Butterfly.round (if isMax then maxWord ty else FieldOp.add.eval ty) row
    for p in pairs do
      if p.leftRank == rank then
        out := out.push ⟨if isMax then "max-pair" else "fp-add", step, dest, #[stride, p.left, p.right,
          ← partialAt row stride p.left, ← partialAt row stride p.right,
          ← partialAt next (2 * stride) p.left]⟩
    row := next
    stride := 2 * stride
  if pids.contains 0 then
    let root ← partialAt row stride 0
    unless root == (← value inputs dest 0) do throw "pairwise reduction disagrees with the reference"
    out := out.push ⟨"root", step, dest, #[0, root]⟩
  return out

/-- The outer traversal follows source order. Within a wait and a
    reduction the adapter visits its PID-indexed map in increasing order. -/
def expected (plan : Plan S n) (inputs : Inputs) (r : Fin n) : Except String Trace := do
  let projection := plan.project r
  let pids := projection.pids.mergeSort
  let nodes := (S.nodes.list ()).length
  let mut out := #[]
  let mut pending : Std.HashMap Nat Pending := {}
  for op in projection.steps, i in [:projection.steps.length] do
    match op with
    | .exchange ticket src dir rows =>
      let (events, issued) ← issue inputs i ticket src dir (projection.ty src) rows out
      out := events
      pending := pending.insert ticket issued
    | .world (.join ticket members dest) =>
      let total := members.count nodes
      let discard := if dest.isNone then 1 else 0
      out := out.push ⟨"wait", i, ticket, #[total, discard]⟩
      if let some group := pending[ticket]? then
        if group.count != 0 then
          out := out.push ⟨"completed", i, ticket, #[group.issued, group.count]⟩
          for args in group.receipts do
            out := out.push ⟨"received", i, ticket, args⟩
        pending := pending.erase ticket
      let owners := pids.filter members.includes
      out := out.push ⟨"join", i, ticket, #[total, discard, owners.length, total]⟩
      for pid in owners do
        out := out.push ⟨"published", i, ticket, #[pid, ← value inputs ticket pid]⟩
    | .fieldAdd dest _ _ | .fpField dest .. =>
      for pid in pids do
        out := out.push ⟨"published", i, dest, #[pid, ← value inputs dest pid]⟩
    | .fpReduce dest src ty | .reduceMax dest src ty =>
      out ← pairwise inputs projection pids r.val i dest src ty (op matches .reduceMax ..) out
    | .world (.broadcast dest src root) =>
      -- Every logical PID gets the same bits, irrespective of the borrower.
      let bits ← value inputs dest 0
      out := out.push ⟨"broadcast", i, dest, #[src, root, (projection.ty src).code, bits]⟩
      for pid in pids do
        out := out.push ⟨"published", i, dest, #[pid, bits]⟩
    | .world (.sum dest src root) =>
      let mut sum : UInt64 := 0
      for pid in pids do
        let x ← value inputs src pid
        sum := sum + x.toUInt64
        out := out.push ⟨"term", i, dest, #[src, pid, x, sum.toNat]⟩
      out := out.push ⟨"reduce", i, dest, #[src, root, 1, sum.toNat]⟩
      if r.val == root then
        out := out.push ⟨"root", i, dest, #[0, ← value inputs dest 0]⟩
    | .memory action =>
      let (id, code) := memoryKey action
      out := out.push ⟨"memory", i, id, #[code]⟩
      if let .shardSum _ dest := action then
        for pid in pids do out := out.push ⟨"published", i, dest, #[pid, ← value inputs dest pid]⟩
    | _ => continue
  unless pending.isEmpty do throw "unconsumed exchange"
  return out

def Matches (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace) : Prop :=
  ∀ r, expected plan inputs r = .ok (actual r)

theorem Matches.unique {plan : Plan S n} {inputs : Inputs} {a b : Fin n → Trace}
    (ha : Matches plan inputs a) (hb : Matches plan inputs b) : a = b :=
  funext fun r => Except.ok.inj ((ha r).symm.trans (hb r))

def compareRun (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace) :
    Except String (PLift (Matches plan inputs actual)) :=
  RankTrace.compareRanks (expected plan inputs) actual

end LLVOS.Protocol.Native
