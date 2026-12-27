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
  | .awaitTask id => (id, 2)
  | .borrow id _ => (id, 3)
  | .sum id _ => (id, 4)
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

private def issue (inputs : Inputs) (step ticket src : Nat) (dir : Direction)
    (rows : List Channel) (events : Trace) : Except String (Trace × Pending) := do
  let mut out := events.push ⟨"exchange", step, ticket, #[src, dir.code, rows.length]⟩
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
    out := out.push ⟨"irecv", step, ticket, header⟩
    receipts := receipts.push (header ++ #[← value inputs ticket c.pid, step])
    count := count + 1
  for c in (rows.filter (·.sendRank.isSome)).mergeSort (·.pid ≤ ·.pid) do
    let some peer := c.sendRank | throw "missing send peer"
    let some toPid := c.destination | throw "missing send destination"
    out := out.push ⟨"isend", step, ticket,
      #[src, dir.code, c.pid, toPid, peer, 0, 1, ← value inputs src c.pid]⟩
    count := count + 1
  return (out, ⟨step, count, receipts⟩)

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
      let (events, issued) ← issue inputs i ticket src dir rows out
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
    | .fieldAdd dest _ _ =>
      for pid in pids do
        out := out.push ⟨"published", i, dest, #[pid, ← value inputs dest pid]⟩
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
