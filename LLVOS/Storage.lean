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
  | .localView => ABI.route.localView
  | .importedMapping => ABI.route.shared
  | .mpiWindow => ABI.route.rma
  | .messages => ABI.route.messages
  | .stagedMessages => 4

private def rightCode : Right → Nat
  | .read => ABI.access.read
  | .write => ABI.access.write
  | .accumulate _ => ABI.access.add

/-- A contiguous piece of a task. The packed address and the logical
    index advance independently when multiple shards share a rank. -/
structure Span where
  shard : Nat
  rank : Nat
  start : Nat
  count : Nat
  first : Nat
  deriving Inhabited, Repr

@[expose] def spans : List (Shard S) → Nat → Nat → List Span
  | [], _, _ => []
  | s :: ss, i, first =>
    let n := s.bytes.length / 8
    ⟨i, s.device, s.bytes.start / 8, n, first⟩ :: spans ss (i+1) (first+n)

@[expose] def spansTR (ss : List (Shard S)) (i first : Nat) : List Span :=
  go ss i first []
where
  go : List (Shard S) → Nat → Nat → List Span → List Span
    | [], _, _, acc => acc.reverse
    | s :: tail, j, k, acc =>
      let n := s.bytes.length / 8
      go tail (j+1) (k+n) (⟨j, s.device, s.bytes.start / 8, n, k⟩ :: acc)

@[csimp] theorem spans_eq_spansTR : @spans = @spansTR := by
  funext S ss i first
  have loop (xs : List (Shard S)) (j k : Nat) (acc : List Span) :
      spansTR.go xs j k acc = acc.reverse ++ spans xs j k := by
    induction xs generalizing j k acc with
    | nil => simp [spansTR.go, spans]
    | cons x xs ih => simp [spansTR.go, spans, ih]
  simp [spansTR, loop]

private def localSpans (ss : List (Shard S)) (first : Nat) : Nat → List Span :=
  let all := spans ss 0 first
  fun rank => all.filter (·.rank == rank)

/-- Numeric ABI between the checked specializer and the native adapters.
    The closure emits only this rank's local allocation and task spans. -/
structure Command where
  args : Nat → List Nat
  taskSpans : Nat → List Span := fun _ => []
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
  -- The owner must undo the physical grouping before any floating
  -- addition. Each participating PID occupies one ordinal per issue.
  let order := if w.view.ty.isFloat && w.right.group?.isSome then
      w.view.ty.code :: ((S.nodes.list ()).filter (w.user.selected d)).map d.rank
    else []
  [ABI.memory.borrow, id, w.view.region, plan.borrower, rightCode w.right, w.right.group?.getD 0,
    plan.ranks.length, plan.rows.length] ++ plan.ranks.map Fin.val ++ rows ++ order

/-- Rows use physical offsets in the local arena. The read separately
    enumerates every local PID, including those without any borrowed words. -/
private def shardCommand (d : Protocol.Direct S n) (v : Slice) (field : Nat) (write : Bool) : Command :=
  let parts := parts d.placement.toHom v
  { args := fun rank =>
    let pids := if h : rank < n then
        if write then [] else Target.all.localPids d ⟨rank, h⟩
      else []
    let rows := parts.filter (·.device == rank)
    [if write then ABI.memory.shardFill else ABI.memory.shardSum, v.region, field, pids.length, rows.length] ++ pids ++
      rows.flatMap fun s => [d.index s.owner, s.bytes.start / 8, s.bytes.length / 8] }

/-- Each row names one packed local span and the two input words at its
    logical boundaries. Adjacent shards need not run on adjacent ranks. -/
private def stencil (shards : List (Shard S)) (id : Nat) (dst : Slice) (src worker : Nat) :
    Command :=
  let ss := shards.toArray
  let taskSpans := localSpans shards 0
  { worker := some worker, taskSpans, args := fun rank => Id.run do
  let missing := (2^64 - 1, 2^64 - 1)
  let mut rows := #[]
  for s in taskSpans rank do
    let (left, before) := if s.shard == 0 then missing else
      match ss[s.shard-1]? with
      | some prev => (prev.device, prev.bytes.stop / 8 - 1)
      | none => missing
    let (right, after) := match ss[s.shard+1]? with
      | some next => (next.device, next.bytes.start / 8)
      | none => missing
    rows := rows.push [s.start, s.count, s.first, left, before, right, after]
  return [ABI.memory.stencil, id, src, dst.region, dst.total, rows.size] ++ rows.toList.flatten }

private def prepare (d : Protocol.Direct S n) (t : Window.Builder d) (i : Nat)
    (op : MemoryOp) (domains : Array Nat) :
    Except String (Command × Window.Builder d) := do
  let φ := d.placement.toHom
  match op with
  | .alloc v =>
    let ss := shards φ v.total
    let reserve := fun r => capacity (ss.filter (·.device == r))
    return ({ reserve, hostBytes := fun _ => totals domains ss, args := fun r =>
      [ABI.memory.alloc, v.region, if v.shared then 1 else 0, reserve r / 8] }, t)
  | .launch id v s value =>
    let mode := if !s.args.isEmpty then 2 else if value.isNone then 1 else 0
    let scalar := if s.args.isEmpty then value else s.uniform?
    let taskSpans := localSpans (parts φ v) v.first
    return ({ worker := some s.worker, taskSpans, args := fun rank =>
      let rows := taskSpans rank
      [ABI.memory.launch, id, v.region, mode, (scalar.getD 0).toNat, v.count, rows.length] ++
        rows.flatMap (fun s => [s.start, s.count, s.first]) }, t)
  | .startRead id v => return (fixed [ABI.memory.startRead, id, v.region], t)
  | .stencil id dst src k => return (stencil (shards φ dst.total) id dst src k.worker, t)
  | .finishRead id region => return (fixed [ABI.memory.finishRead, id, region], t)
  | .lend id w =>
    let rows := parts φ w.view
    let args := [ABI.memory.argument, id, w.view.region, rightCode w.right, w.right.group?.getD 0,
      w.view.ty.code, w.view.count, rows.length, w.view.first] ++
      rows.flatMap fun s => [s.device, s.bytes.start / 8, s.bytes.length / 8]
    return (fixed args, t)
  | .dispatch id k x => return (fixed ([ABI.memory.dispatch, id, k.params.size, x.size] ++
      ((List.range k.params.size).map k.access) ++ x.toList.map UInt64.toNat), t)
  | .reclaim id commit => return (fixed [ABI.memory.reclaim, id, commit.toNat], t)
  | .awaitTask id => return (fixed [ABI.memory.wait, id], t)
  | .borrow id w =>
    let plan ← Window.prepare d id w domains
    return (fixed (descriptor id plan), t.start i id plan)
  | .shardSum v dest => return (shardCommand d v dest false, t)
  | .shardFill v src => return (shardCommand d v src true, t)
  | .sum id dest | .maximum id dest => return (fixed [ABI.memory.read, id, dest], t.issue i id)
  | .put id value => return (fixed [ABI.memory.put, id, value.toNat], t.issue i id)
  | .add id contributors value =>
    let m := (S.nodes.list ()).length
    let field := match value with | .field src => some src | _ => none
    return ({ args := fun rank =>
      let users := if h : rank < n then
          contributors.localPids d ⟨rank, h⟩
        else []
      let data := users.flatMap fun pid =>
        [pid, field.getD ((value.scalar rank n pid m).getD 0).toNat]
      [ABI.memory.add, id, if field.isSome then 1 else 0, users.length] ++ data }, t.issue i id)
  | .close id commit => return (fixed [ABI.memory.close, id, if commit then 1 else 0], ← t.close i id commit)
  | .free id => return (fixed [ABI.memory.free, id], t)

/-- Control-flow blocks have already checked the incoming handle set and
    commit decision. Build only the ABI payload here. The concrete path
    recovers the complete epoch schedule at replay. -/
def command (d : Protocol.Direct S n) (op : MemoryOp)
    (domains : Array Nat) : Except String Command := do
  if let .close id commit := op then return fixed [ABI.memory.close, id, if commit then 1 else 0]
  return (← prepare d {} 0 op domains).1

/-- The same typed plan supplies the ABI rows and the checked epoch.
    Only compact site lists and fragment descriptors are needed here. -/
def commands (p : CheckedProgram) (d : Protocol.Direct S n) (domains : Array Nat := #[])
    (_version := ABI.trace) :
    Except String (Array Command × Window.Schedule d p.program.ops) := do
  if !domains.isEmpty then RankTrace.checkDomains p.program.needsDomains n domains
  let mut usage : Usage := { live := Array.replicate (max 1 domains.size) 0 }
  let mut cmds := #[]
  let mut t : Window.Builder d := {}
  for op in p.program.ops, i in [:p.program.ops.size] do
    if let .memory action := op then
      let (cmd, next) ← prepare d t i action domains
      if let some limit := p.program.policy.hostLimit then
        usage ← usage.step limit cmd action
      cmds := cmds.push cmd
      t := next
  return (cmds, ← t.finish p.program.ops)

end LLVOS.Storage
