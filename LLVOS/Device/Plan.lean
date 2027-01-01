module

public import LLVOS.Device
public import LLVOS.Input
public import LLVOS.Control.Reference
import LLVOS.Control.Specialize
public import LLVOS.Window.Inspect

public section

/-! Offline plans are deterministic specifications. A plan or synthetic
    completion trace is never evidence of execution on a physical GPU. -/

namespace LLVOS.Device
open Lean Storage

structure Plan where
  description : Json
  waits : Array (Nat × Stamp)

private structure Path where
  checked : CheckedProgram
  identity : String
  reference : Bool
  entries : Array Kernel

private def groupCount (s : Span) : Except String Nat := do
  let blocks := groups s.count
  if blocks > 2147483647 then throw "device span exceeds the 1D grid limit"
  return blocks

/-- A static control block needs no data execution. When arguments,
    Windows or control flow are computed, replay the same finite path as
    the CPU oracle, with fresh dynamic sites on each visit. -/
private def path (e : Execution) (n rank : Nat) : Except String Path := do
  match e with
  | .llvm .. => throw "device planning requires a checked @boot program"
  | .llo p => return ⟨p, p.encode, false, ← kernels p.program⟩
  | .control p inv =>
    let identity := inv.map Control.Invocation.encode |>.getD p.code.encode
    let entries ← kernels p.program
    if let #[b] := p.code.blocks then
      if b.edges.isEmpty && !(b.actions.any (· matches .apply .. | .readRange ..)) then
        if let .ok straight := p.program.check then return ⟨straight, identity, false, entries⟩
    -- Check all possible blocks before allocating the oracle's buffers.
    -- The device module also includes workers on untaken paths.
    let projection ← Control.project p n rank
    for cmd in projection.commands do
      for s in cmd.taskSpans rank do discard <| groupCount s
    return ⟨(← Control.Reference.run p n).path, identity, true, entries⟩

private structure Allocation where
  generation : Nat
  words : Nat

private structure Flight where
  ticket : Nat
  events : Array Stamp

private def access (live : Std.HashMap Nat Allocation) (region : Nat) (right : String)
    (span : Span) : Except String Json := do
  let some a := live[region]? | throw s!"inactive device region {region}"
  unless span.count > 0 && span.start + span.count ≤ a.words do
    throw s!"invalid packed span for region {region}"
  return Json.mkObj [("region", toJson region), ("generation", toJson a.generation),
    ("right", toJson right), ("firstByte", toJson (8 * span.first)),
    ("packedByte", toJson (8 * span.start)), ("bytes", toJson (8 * span.count))]

/-- Use the storage projection shared with the CPU adapter. Index starts
    are absolute. A fill has stride zero. A map reads the corresponding
    packed span through a separate, checked input loan. -/
private def dispatch (live : Std.HashMap Nat Allocation) (rank serial ticket : Nat)
    (dst : Slice) (src : Option Nat) (literal : Option UInt64) (ks : Array Kernel)
    (cmd : Storage.Command) : Except String (Flight × Array Json) := do
  let some a := live[dst.region]? | throw "missing device allocation"
  let some kernel := ks.find? (fun k => cmd.worker == some k.id && k.input == src.isSome)
    | throw "missing device kernel"
  let mut events := #[]
  let mut calls := #[]
  for s in cmd.taskSpans rank do
    unless s.rank == rank && dst.first ≤ s.first && s.first + s.count ≤ dst.stop do
      throw "device span outside its logical loan"
    let blocks ← groupCount s
    let mut loans := #[← access live dst.region "write" s]
    let mut args := [("count", toJson s.count)]
    if let some r := src then
      if r == dst.region then throw "overlapping device input and output"
      loans := loans.push (← access live r "read" s)
    else
      args := args ++ [("start", toJson ((literal.map UInt64.toNat).getD s.first)),
        ("stride", toJson literal.isNone.toNat)]
    let stamp : Stamp := ⟨rank, rank, 1, ticket, ticket, dst.region, a.generation, serial + events.size⟩
    events := events.push stamp
    calls := calls.push (Json.mkObj [
      ("kernel", .str kernel.name), ("scalars", Json.mkObj args), ("loans", toJson loans),
      ("first", toJson s.first), ("groups", toJson blocks), ("inactive", toJson (blocks*width - s.count)),
      ("event", toJson stamp)])
  return (⟨ticket, events⟩, calls)

private def kind : MemoryOp → String
  | .lend .. => "slice-begin"
  | .dispatch .. => "slice-dispatch"
  | .reclaim .. => "slice-return"
  | .alloc .. => "allocate"
  | .launch .. | .stencil .. => "launch"
  | .awaitTask .. => "wait"
  | .startRead .. => "read-begin"
  | .finishRead .. => "read-end"
  | .borrow .. => "window"
  | .close .. => "close"
  | .free .. => "release"
  | .maximum .. => "maximum"
  | .sum .. => "sum"
  | .put .. => "put"
  | .add .. => "add"
  | .shardSum .. => "shard-sum"
  | .shardFill .. => "shard-fill"

def plan (e : Execution) (size rank : Nat) : Except String Plan := do
  if h : rank < size then
    let ⟨p, identity, ranReference, ks⟩ ← path e size rank
    let resolved ← Protocol.bind p size
    let (cmds, schedule) ← Storage.commands p resolved.transport
    let mut steps := #[]
    let mut waits := #[]
    let mut pending : Std.HashMap Nat (Array Stamp) := {}
    let mut live : Std.HashMap Nat Allocation := {}
    let mut serial := 1
    let mut pos := 0
    for op in p.program.ops, i in [:p.program.ops.size] do
      let .memory action := op | continue
      let some cmd := cmds[pos]? | throw "missing storage command"
      pos := pos + 1
      let mut fields := [("step", toJson i), ("kind", .str (kind action))]
      let mut launch? : Option (Flight × Array Json) := none
      match action with
      | .alloc v =>
        let a : Allocation := ⟨i+1, cmd.reserve rank / 8⟩
        live := live.insert v.region a
        fields := fields ++ [("region", toJson v.region), ("generation", toJson a.generation),
          ("bytes", toJson (8 * a.words))]
      | .free region =>
        live := live.erase region
        fields := ("region", toJson region) :: fields
      | .launch ticket dst _ value =>
        launch? := some (← dispatch live rank serial ticket dst none value ks cmd)
      | .stencil ticket dst src _ =>
        launch? := some (← dispatch live rank serial ticket dst (some src) none ks cmd)
      | .awaitTask ticket =>
        let some events := pending[ticket]? | throw s!"missing device ticket {ticket}"
        pending := pending.erase ticket
        waits := waits ++ events.map (i, ·)
        fields := fields ++ [("ticket", toJson ticket), ("events", toJson events)]
      | .borrow id w =>
        fields := fields ++ [("handle", toJson id), ("region", toJson w.view.region),
          ("first", toJson w.view.first), ("count", toJson w.view.count)]
      | _ => fields := ("operation", toJson action) :: fields
      if let some (flight, calls) := launch? then
        serial := serial + calls.size
        pending := pending.insert flight.ticket flight.events
        fields := fields ++ [("ticket", toJson flight.ticket), ("calls", toJson calls)]
      steps := steps.push (Json.mkObj fields)
    unless pending.isEmpty && pos == cmds.size do throw "incomplete device schedule"
    let json := Json.mkObj ([
      ("version", toJson 1), ("mode", .str "offline"), ("size", toJson size), ("rank", toJson rank),
      ("program", .str identity), ("referencePath", toJson ranReference),
      ("kernels", toJson (ks.map (·.description))), ("groupWidth", toJson width),
      ("steps", toJson steps)] ++ schedule.describeRank ⟨rank, h⟩)
    return ⟨json, waits⟩
  throw s!"rank {rank} outside MPI world of size {size}"

/-- Compare the complete program, placement, transfers and issue order.
    Require one successful, scoped event per nonempty dispatch at its own
    wait. Empty ranks have the same logical wait and no fabricated event. -/
def Plan.check (p : Plan) (trace : Json) : Except String Unit := do
  let claimed ← trace.getObjVal? "plan"
  unless claimed == p.description do throw "device plan differs from the checked projection"
  let records ← trace.getObjValAs? (Array Json) "receipts"
  unless records.size == p.waits.size do throw s!"expected {p.waits.size} device completions"
  for (step, stamp) in p.waits, record in records do
    let atStep ← record.getObjValAs? Nat "step"
    unless step == atStep do throw s!"device completion must be observed at wait step {step}"
    let receipt ← record.getObjValAs? Receipt "receipt"
    discard <| join (some stamp) receipt

end LLVOS.Device
