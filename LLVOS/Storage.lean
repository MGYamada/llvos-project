module

public import LLVOS.Window.Builder
public import LLVOS.RankTrace

public section

/-! The placement maps logical shards into rank-local packed arrays. The
    reference interpreter uses global indices and does not share this code. -/

namespace LLVOS.Storage

open FinSystem Memory

variable {S : FinSystem} {n : Nat}

def backendCode : Backend → Nat
  | .localView => 0
  | .importedMapping => 1
  | .mpiWindow => 2
  | .messages => 3
  | .stagedMessages => 4

private def rightCode : Right → Nat
  | .read => 0
  | .write => 1
  | .accumulate _ => 2

/-- Numeric ABI between the checked specializer and the native adapters.
    The closure emits only this rank's local allocation and task spans. -/
structure Command where
  args : Nat → List Nat
  worker : Option Nat := none
  reserve : Nat → Nat := fun _ => 0
  hostBytes : Unit → Array Nat := fun _ => #[]
  deriving Inhabited

/-- Charge each owned fragment to its rank's domain leader. A borrowed
    peer mapping does not own a second copy. Offline, an omitted map is a
    single host. This calculation is only needed with a host limit. -/
private def totals (domains : Array Nat) (ss : List (Shard S)) : Array Nat :=
  ss.foldl (fun usage s =>
    let leader := domains[s.device]?.getD 0
    usage.modify leader (· + s.bytes.length)) (Array.replicate (max 1 domains.size) 0)

private structure Usage where
  live : Array Nat
  allocations : List (Nat × Array Nat) := []

private def Usage.step (u : Usage) (limit : Nat) (cmd : Command) (op : MemoryOp) :
    Except String Usage := do
  match op with
  | .alloc v =>
    let bytes := cmd.hostBytes ()
    let live := u.live.zipWith (· + ·) bytes
    for amount in live, leader in [:live.size] do
      if amount > limit then
        throw s!"host led by rank {leader} needs {amount} arena bytes, limit is {limit}"
    return ⟨live, (v.region, bytes) :: u.allocations⟩
  | .free id =>
    let some bytes := u.allocations.lookup id | throw "missing allocation during host admission"
    return ⟨u.live.zipWith (· - ·) bytes, u.allocations.eraseP (·.1 == id)⟩
  | _ => return u

private def fixed (args : List Nat) : Command := { args := fun _ => args }

def descriptor {d : Protocol.Direct S n} {w : Window} (id : Nat) (plan : Window.Plan d w) :
    List Nat :=
  let rows := plan.rows.flatMap fun r => r.words ++ [backendCode r.backend]
  [3, id, w.view.region, plan.borrower, rightCode w.right, w.right.group?.getD 0,
    plan.ranks.length, plan.rows.length] ++ plan.ranks.map Fin.val ++ rows

/-- Rows use physical offsets in the local arena. The read separately
    enumerates every local PID, including those without any borrowed words. -/
private def shardCommand (d : Protocol.Direct S n) (v : Slice) (field : Nat) (write : Bool) : Command :=
  let parts := parts d.placement.toHom v
  { args := fun rank =>
    let pids := if h : rank < n then
        if write then [] else Target.all.localPids d ⟨rank, h⟩
      else []
    let rows := parts.filter (·.device == rank)
    [if write then 10 else 9, v.region, field, pids.length, rows.length] ++ pids ++
      rows.flatMap fun s => [d.index s.owner, s.bytes.start / 8, s.bytes.length / 8] }

/-- Each row names one packed local span and the two input words at its
    logical boundaries. Adjacent shards need not run on adjacent ranks. -/
private def stencil (ss : Array (Shard S)) (id : Nat) (dst : Slice) (src worker : Nat) :
    Command := { worker := some worker, args := fun rank => Id.run do
  let missing := (2^64 - 1, 2^64 - 1)
  let mut first := 0
  let mut rows := #[]
  for s in ss, i in [:ss.size] do
    let count := s.bytes.length / 8
    if s.device == rank then
      let (left, before) := if i == 0 then missing else
        match ss[i-1]? with
        | some prev => (prev.device, prev.bytes.stop / 8 - 1)
        | none => missing
      let (right, after) := match ss[i+1]? with
        | some next => (next.device, next.bytes.start / 8)
        | none => missing
      rows := rows.push [s.bytes.start / 8, count, first, left, before, right, after]
    first := first + count
  return [12, id, src, dst.region, dst.total, rows.size] ++ rows.toList.flatten }

private def prepare (d : Protocol.Direct S n) (t : Window.Builder d) (i : Nat)
    (op : MemoryOp) (domains : Array Nat) (legacyRma : Bool) :
    Except String (Command × Window.Builder d) := do
  let φ := d.placement.toHom
  match op with
  | .alloc v =>
    let ss := shards φ v.total
    let reserve := fun r => capacity (ss.filter (·.device == r))
    return ({ reserve, hostBytes := fun _ => totals domains ss, args := fun r =>
      [0, v.region, if v.shared then 1 else 0, reserve r / 8] }, t)
  | .launch id v k value =>
    let mut first := v.first
    let mut spans := #[]
    for s in parts φ v do
      let count := s.bytes.length / 8
      spans := spans.push (s.device, [s.bytes.start / 8, count, first])
      first := first + count
    return ({ worker := some k, args := fun rank =>
      let rows := spans.toList.filter (·.1 == rank)
      [1, id, v.region, if value.isNone then 1 else 0, (value.getD 0).toNat, v.count, rows.length] ++
        rows.flatMap Prod.snd }, t)
  | .startRead id v => return (fixed [11, id, v.region], t)
  | .stencil id dst src k => return (stencil (shards φ dst.total).toArray id dst src k.worker, t)
  | .finishRead id region => return (fixed [13, id, region], t)
  | .awaitTask id => return (fixed [2, id], t)
  | .borrow id w =>
    let plan ← Window.prepare d id w domains legacyRma
    return (fixed (descriptor id plan), t.start i id plan)
  | .shardSum v dest => return (shardCommand d v dest false, t)
  | .shardFill v src => return (shardCommand d v src true, t)
  | .sum id dest => return (fixed [4, id, dest], t.issue i id)
  | .put id value => return (fixed [5, id, value.toNat], t.issue i id)
  | .add id contributors value =>
    let m := (S.nodes.list ()).length
    let field := match value with | .field src => some src | _ => none
    return ({ args := fun rank =>
      let users := if h : rank < n then
          contributors.localPids d ⟨rank, h⟩
        else []
      let data := users.flatMap fun pid =>
        [pid, field.getD ((value.scalar rank n pid m).getD 0).toNat]
      [6, id, if field.isSome then 1 else 0, users.length] ++ data }, t.issue i id)
  | .close id commit => return (fixed [7, id, if commit then 1 else 0], ← t.close i id commit)
  | .free id => return (fixed [8, id], t)

/-- Control-flow blocks have already checked the incoming handle set and
    commit decision. Build only the ABI payload here. The concrete path
    recovers the complete epoch schedule at replay. -/
def command (d : Protocol.Direct S n) (op : MemoryOp)
    (domains : Array Nat) : Except String Command := do
  if let .close id commit := op then return fixed [7, id, if commit then 1 else 0]
  return (← prepare d {} 0 op domains false).1

/-- The same typed plan supplies the ABI rows and the checked epoch.
    Only compact site lists and fragment descriptors are needed here. -/
def commands (p : CheckedProgram) (d : Protocol.Direct S n) (domains : Array Nat := #[])
    (version := CheckedProgram.imageVersion) :
    Except String (Array Command × Window.Schedule d p.program.ops) := do
  if !domains.isEmpty then RankTrace.checkDomains p.program.needsDomains n domains
  let mut usage : Usage := { live := Array.replicate (max 1 domains.size) 0 }
  let mut cmds := #[]
  let mut t : Window.Builder d := {}
  for op in p.program.ops, i in [:p.program.ops.size] do
    if let .memory action := op then
      let (cmd, next) ← prepare d t i action domains (version < 5)
      if let some limit := p.program.policy.hostLimit then
        usage ← usage.step limit cmd action
      cmds := cmds.push cmd
      t := next
  return (cmds, ← t.finish p.program.ops)

end LLVOS.Storage
