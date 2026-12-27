module

public import LLVOS.Lifetime.Tickets
public import LLVOS.Lifetime.Fields

@[expose] public section

/-! Decode actual resource events. A successful Testall retires a vector
    during a CPU wait. Its position can vary between runs. The release of
    the field loan is a separate, deterministic event at the ticket wait. -/

namespace LLVOS.Lifetime

/-- Exchange requests can retire during CPU progress. A butterfly always
    retires its requests inside the issuing stage, so keep `fp-retired`. -/
def stable (t : Trace) : Trace := t.filter (·.kind != "retired")

/-- The events on either side of a sequence of retirements identify
    the blocking wait or CPU future being progressed. -/
def allowed (before after : Record) (e : Record) : Bool :=
  before.step == e.step && after.step == e.step &&
    match e.args.toList with
    | [count, blocking, cleared] =>
      count > 0 && cleared == count &&
      if blocking == 1 then
        before.kind == "waiting" && after.kind == "field" &&
        before.handle == e.handle && after.handle == e.handle
      else
        blocking == 0 &&
        ((before.kind == "task-wait" && (after.kind == "task-done" || after.kind == "domain-sync")) ||
         ((before.kind == "waiting" || before.kind == "job-done") && after.kind == "job-done" &&
          before.handle == after.handle))
    | _ => false

def timing (t : Trace) (i : Nat) : Bool := Id.run do
  let some e := t[i]? | return false
  if e.kind != "retired" then return true
  let some a := (t.extract 0 i).reverse.find? (·.kind != "retired") | return false
  let some b := (t.extract (i+1) t.size).find? (·.kind != "retired") | return false
  return allowed a b e

def Timely (t : Trace) : Prop := ∀ i ∈ List.range t.size, timing t i = true

instance (t : Trace) : Decidable (Timely t) := by unfold Timely; infer_instance

def arenaNeeds (t : Trace) (id : Nat) : List Key :=
  if t.any (fun x => x.kind == "map-open" && x.handle == id) then [.arena id, .lock id]
  else [.arena id]

/-- A returned but uncommitted additive handle retains its physical loan.
    Only an unwindow record removes the corresponding lease. -/
def changesOf (t : Trace) (e : Record) : List Change :=
  let k := e.handle
  match e.kind, e.args.toList with
  | "init", [5, 0, _, 1, 1] | "ready", [_, _] | "finalized", [1] => []
  | "comm-open", [_, _] => [.take .domain []]
  | "comm-free", [1] => [.give .domain]
  | "jit-open", [] => [.take .jit []]
  | "jit-free", [] => [.give .jit]
  | "workers", [_] => [.take .workers [.jit]]
  | "group", [] => [.take (.group k) [.workers]]
  | "job", [pid] => [.take (.job k pid) [.group k]]
  | "job-done", [pid] => [.give (.job k pid)]
  | "read-loan", [src, _] =>
    [.take (.group k) [.workers], .take (.reader k) [.field src, .group k]]
  | "request", [index, _, _] => [.take (.request k index) [.reader k]]
  | "retired", [count, _, cleared] =>
    -- Do not allocate a vector on the authority of an untrusted count.
    if 0 < count && count ≤ t.size && count == cleared then
      (List.range count).map fun i => .give (.request k i)
    else [.invalid]
  | "waiting", [] => [.use (.group k)]
  | "read-return", [src, _] => [.use (.field src), .give (.reader k)]
  | "waited", [] => [.give (.group k)]
  | "broadcast", [src, _, _] => [.use (.field src)]
  | "field-add", [a, b] => [.use (.field a), .use (.field b)]
  | "fp-field", [a, b, _, _] => [.use (.field a), .use (.field b)]
  | "fp-begin", [src, _] => [.use (.field src)]
  -- Each stage owns fresh send and receive buffers. A slot may be
  -- reused at the next stride only after its own Waitall has cleared it.
  | "fp-stage", [stride, _, _] => [.take (.fpBuffers k stride) [.workers]]
  | "fp-request", [stride, slot, _, _] =>
    [.take (.fpRequest k stride slot) [.fpBuffers k stride]]
  | "fp-retired", [stride, count, cleared] =>
    if 0 < count && count ≤ t.size && count == cleared then
      (List.range count).map fun i => .give (.fpRequest k stride i)
    else [.invalid]
  | "fp-end", [stride] => [.give (.fpBuffers k stride)]
  | "field", [_] => [.take (.field k) [.workers]]
  | "drop", [_] => [.give (.field k)]
  | "arena", [_, _] => [.take (.arena k) [.workers]]
  | "map-open", [_, _] => [.take (.mapping k) [.arena k, .domain]]
  | "lock", [] => [.take (.lock k) [.mapping k]]
  | "domain-sync", [region] => [.use (.lock region)]
  | "unlock", [] => [.give (.lock k)]
  | "map-free", [1] => [.give (.mapping k)]
  | "arena-free", [] => [.give (.arena k)]
  | "host-release", [] => [.use .domain]
  | "stencil-read", [region] => [.take (.inputRead k) (arenaNeeds t region)]
  | "stencil-return", [_] => [.give (.inputRead k)]
  | "task", [region, input, center] =>
    [.take (.task k) (.inputRead input :: .inputRead center :: arenaNeeds t region)]
  | "task", [region, input] => [.take (.task k) (.inputRead input :: arenaNeeds t region)]
  | "task", [region] => [.take (.task k) (arenaNeeds t region)]
  | "task-wait", [] => [.use (.task k)]
  | "task-done", [_, _] => [.give (.task k)]
  | "window", [region, _, _] => [.take (.window k) (arenaNeeds t region)]
  | "rma-open", [_, _] => [.take (.rma k) [.window k]]
  | "epoch-start", [_, _, _] => [.take (.fence k) [.rma k]]
  | "epoch-end", [_, _, _] => [.give (.fence k)]
  | "rma-free", [1] => [.give (.rma k)]
  | "committed", [_, _, _] => [.use (.window k)]
  | "unwindow", [] => [.give (.window k)]
  | "closed-window", [0] => [.use (.window k)]
  | "closed-window", [1] => []
  | "drain", [0, 0, 0, 0, _] => [.drain]
  | "joined", [_, 0] => [.give .workers]
  | "finalize", [1, 1, 1] => [.finalize true]
  | "finalize", [1, 1, 0] => [.finalize false]
  | _, _ => [.invalid]

def changes (t : Trace) : List Change := t.toList.flatMap (changesOf t)

def onOwner (e : Record) : Bool :=
  match e.kind with
  | "init" => match e.args.toList with
    | [5, 0, level, 1, 1] => level ≥ 1 && level ≤ 3
    | _ => false
  | "finalize" => e.args == #[1, 1, 1] || e.args == #[1, 1, 0]
  | "finalized" => e.args == #[1]
  | _ => true

structure Safe (p : CheckedProgram) (result : Outcome) (t : Trace) : Prop where
  lifecycle : observed t = result.lifecycle p
  owner : ∀ e ∈ t.toList, onOwner e = true
  timely : Timely t
  discharged : tickets [] t.toList = some []
  clean : replay [] (changes t) = some []
  fields : Fields t

def check (p : CheckedProgram) (result : Outcome) (t : Trace) :
    Except String (PLift (Safe p result t)) := do
  let .isTrue lifecycle := decEq (observed t) (result.lifecycle p)
    | throw "observed events disagree with the checked World lifecycle"
  let .isTrue owner := (inferInstance : Decidable (∀ e ∈ t.toList, onOwner e = true))
    | throw "initialization or finalization thread mismatch"
  let .isTrue timely := (inferInstance : Decidable (Timely t))
    | throw "request retirement outside its wait or CPU progress interval"
  let .isTrue discharged := decEq (tickets [] t.toList) (some [])
    | throw "logical ticket mismatch or pending obligation at drain"
  let .isTrue clean := decEq (replay [] (changes t)) (some [])
    | throw "unbalanced resource lifetime or release with live dependents"
  let .isTrue fields := (inferInstance : Decidable (Fields t))
    | throw "field reader count or ownership disagrees with Access"
  return ⟨⟨lifecycle, owner, timely, discharged, clean, fields⟩⟩

end LLVOS.Lifetime
