module

public import LLVOS.Checked

@[expose] public section

/-! The trace format records actual rank-local operations, in order.
    A data record follows the operation that makes its buffer readable. -/

namespace LLVOS.RankTrace

structure Event where
  kind : String
  step : Nat
  handle : Nat
  args : Array Nat := #[]
  deriving DecidableEq, Repr

def Event.parse (line : String) : Except String Event := do
  let name :: s :: h :: words := line.splitOn " " | throw "incomplete event"
  let some step := decimalNat? s | throw "invalid instruction index"
  let some handle := decimalNat? h | throw "invalid handle"
  let mut args := #[]
  for word in words do
    let some x := decimalNat? word | throw "invalid event word"
    if x ≥ 2^64 then throw "event word exceeds 64 bits"
    args := args.push x
  return ⟨name, step, handle, args⟩

def Event.label (e : Event) :=
  let id := match e.kind with
    | "exchange" | "copy" | "irecv" | "isend" | "received" | "wait" | "completed"
    | "join" | "published" | "group" | "job" | "job-done" | "read-loan" | "request"
    | "retired" | "waiting" | "read-return" | "waited" | "task" | "task-wait" | "task-done" => "ticket"
    | "field" | "field-add" | "fp-field" | "drop" => "field"
    | "fp-term" | "fp-stage" | "fp-irecv" | "fp-isend" | "fp-received" | "fp-completed"
    | "fp-add" | "fp-begin" | "fp-request" | "fp-retired" | "fp-end" => "site"
    | "term" | "reduce" | "root" => "site"
    | _ => "handle"
  s!"{e.kind} step={e.step} {id}={e.handle}"

def Event.fieldName (e : Event) (i : Nat) : String :=
  let names := match e.kind with
    | "exchange" => #["input", "direction", "rows", "type"]
    | "copy" => #["input", "direction", "source", "destination", "value"]
    | "irecv" | "isend" | "received" =>
      let header := #["input", "direction", "source", "destination", "peer", "tag", "count"]
      header ++ (if e.kind == "irecv" then #["type"]
                 else if e.kind == "isend" then #["value", "type"]
                 else #["value", "issued", "type"])
    | "wait" | "join" => #["expected", "discard", "local count", "total"]
    | "completed" => #["issued", "requests"]
    | "published" | "root" => #["pid", "value"]
    | "term" => #["input", "pid", "value", "partial"]
    | "reduce" => #["input", "root", "count", "partial"]
    | "fp-field" => #["left", "right", "type", "operator"]
    | "fp-begin" => #["input", "type"]
    | "fp-term" => #["input", "pid", "value"]
    | "fp-stage" =>
      if e.args.size == 3 then #["stride", "receives", "sends"]
      else #["input", "type", "stride", "receives", "sends", "local pairs"]
    | "fp-irecv" | "fp-isend" | "fp-received" =>
      #["stride", "left", "right", "peer", "tag", "count", "type", "slot", "value"]
    | "fp-request" => #["stride", "slot", "direction", "peer"]
    | "fp-retired" => #["stride", "requests", "null requests"]
    | "fp-completed" => #["stride", "requests"]
    | "fp-add" => #["stride", "left", "right", "left value", "right value", "result"]
    | "fp-end" => #["stride"]
    | "memory" => #["opcode"]
    | "init" => #["MPI major", "MPI minor", "thread level", "owner", "MPI main thread"]
    | "ready" => #["local vote", "global vote"]
    | "comm-open" => #["domain leader", "domain size"]
    | "job" | "job-done" => #["PID"]
    | "request" => #["slot", "direction", "peer"]
    | "retired" => #["count", "blocking", "null requests"]
    | "read-loan" | "read-return" => #["source", "readers"]
    | "drop" => #["reason"]
    | "field-add" => #["left", "right"]
    | "field" => #["entries"]
    | "arena" => #["words", "shared"]
    | "map-open" | "rma-open" => #["bytes", "unit"]
    | "window" => #["region", "mode", "group"]
    | "epoch-start" | "epoch-end" => #["owner", "offset", "count"]
    | "committed" => #["distributed", "applied", "acknowledged"]
    | "closed-window" => #["last"]
    | "drain" => #["pending", "tasks", "windows", "arenas", "fields"]
    | "joined" => #["workers", "fields"]
    | "finalize" => #["owner", "MPI main thread", "JIT live"]
    | "finalized" => #["owner"]
    | "send" | "recv" => #["peer", "tag", "count", "owner", "offset", "span"]
    | "get" | "put" => #["owner", "displacement", "count"]
    | "fence-open" | "fence-close" | "load" | "store" => #["owner", "offset", "count"]
    | "stored" => #["region", "offset", "count"]
    | "snapshot" => #["pid", "value", "partial"]
    | "apply" => #["region", "offset", "before", "delta", "after"]
    | "ack" => #["local fragments", "total fragments"]
    | _ => #[]
  names[i]?.getD s!"word {i}"

def Event.difference (expected actual : Event) : String := Id.run do
  if expected.kind != actual.kind || expected.step != actual.step || expected.handle != actual.handle then
    return s!"expected {expected.label}, got {actual.label}"
  if expected.args.size != actual.args.size then
    return s!"{expected.label} expected {expected.args.size} words, got {actual.args.size}"
  for e in expected.args, a in actual.args, i in [:expected.args.size] do
    if e != a then return s!"{expected.label} {expected.fieldName i} expected {e}, got {a}"
  return s!"{expected.label} event differs"

abbrev Trace := Array Event

def mismatch (expected actual : Trace) : String := Id.run do
  for e in expected, a in actual, i in [:expected.size] do
    if e != a then
      let msg := s!"event {i} {e.difference a}"
      if e.kind == "data" && i > 0 then
        if let some op := expected[i-1]? then
          return s!"{msg} (after {op.kind} {op.args})"
      return msg
  if let some e := expected[actual.size]? then return s!"missing event {actual.size} {e.label}"
  if let some e := actual[expected.size]? then return s!"unexpected event {expected.size} {e.label}"
  return "different event streams"

/-- Only a successful comparison returns evidence. The diagnostic path
    never participates in deciding equality. -/
def compareTrace (expected actual : Trace) : Except String (PLift (actual = expected)) :=
  if ok : actual = expected then .ok ⟨ok⟩ else .error (mismatch expected actual)

def checkRanks {n : Nat} (predicted : Fin n → Except String Trace) (actual : Fin n → Trace)
    (rs : List (Fin n)) :
    Except String (PLift (∀ r ∈ rs, predicted r = .ok (actual r))) :=
  match rs with
  | [] => .ok ⟨by simp⟩
  | r :: rest => do
    match h : predicted r with
    | .error reason => throw s!"rank {r.val} cannot construct trace: {reason}"
    | .ok trace =>
      let same ← (compareTrace trace (actual r)).mapError (fun why => s!"rank {r.val} {why}")
      let tail ← checkRanks predicted actual rest
      return ⟨by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [h, same.down]
        · exact tail.down x hx⟩

def compareRanks {n : Nat} (predicted : Fin n → Except String Trace) (actual : Fin n → Trace) :
    Except String (PLift (∀ r, predicted r = .ok (actual r))) := do
  let same ← checkRanks predicted actual (List.finRange n)
  return ⟨fun r => same.down r (List.mem_finRange r)⟩

end LLVOS.RankTrace
