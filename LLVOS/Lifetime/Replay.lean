module

public import LLVOS.Lifetime.Observation
public import LLVOS.Storage
public import LLVOS.Window.Conformance

public section

/-! The symbolic program and the checked placement determine physical
    resource acquisition and teardown without evaluating any worker.
    A joint readiness vote selects either the user body or an empty drain. -/

namespace LLVOS.Lifetime

variable {S : FinSystem} {n : Nat} {ops : Array Op}

structure Preparation where
  level : Nat
  engine : Bool
  ready : Bool
  deriving DecidableEq, Repr

def preparation (t : Trace) : Except String Preparation := do
  let some init := t.find? (·.kind == "init") | throw "missing initialization"
  let some vote := t.find? (·.kind == "ready") | throw "missing preparation vote"
  let some level := init.args[2]? | throw "missing thread level"
  let some localVote := vote.args[0]? | throw "missing local readiness"
  return ⟨level, t.any (·.kind == "jit-open"), localVote == 1⟩

def beginRun (domains : Array Nat) (r : Fin n) (localState : Preparation)
    (result : Outcome) : Trace := Id.run do
  let mut out := #[RankTrace.Event.mk "init" 0 0 #[5, 0, localState.level, 1, 1]]
  if let some leader := domains[r.val]? then
    out := out.push ⟨"comm-open", 0, 0, #[leader, domains.toList.count leader]⟩
  if localState.engine then out := out.push ⟨"jit-open", 0, 0, #[]⟩
  return out.push ⟨"ready", 0, 0, #[localState.ready.toNat, if result == .success then 1 else 0]⟩

def endRun (domains : Array Nat) (engine : Bool) : Trace := Id.run do
  let mut out := #[]
  if !domains.isEmpty then out := out.push ⟨"comm-free", 0, 0, #[1]⟩
  out := out.push ⟨"finalize", 0, 0, #[1, 1, engine.toNat]⟩
  out := out.push ⟨"finalized", 0, 0, #[1]⟩
  if engine then out := out.push ⟨"jit-free", 0, 0, #[]⟩
  return out

private def requests (step ticket : Nat) (rows : List Protocol.Channel) (events : Trace) : Trace :=
    Id.run do
  let mut out := events
  let mut index := 0
  for c in (rows.filter (·.recvRank.isSome)).mergeSort (·.source.getD 0 ≤ ·.source.getD 0) do
    if let some peer := c.recvRank then
      out := out.push ⟨"request", step, ticket, #[index, 0, peer]⟩
      index := index + 1
  for c in (rows.filter (·.sendRank.isSome)).mergeSort (·.pid ≤ ·.pid) do
    if let some peer := c.sendRank then
      out := out.push ⟨"request", step, ticket, #[index, 1, peer]⟩
      index := index + 1
  return out

private def fpRounds (step dest rank : Nat) (rounds : Array (Array Protocol.Pair))
    (events : Trace) : Trace := Id.run do
  let mut out := events
  let mut stride := 1
  for pairs in rounds do
    let recv := pairs.filter fun p => p.leftRank == rank && p.rightRank != rank
    let send := pairs.filter fun p => p.rightRank == rank && p.leftRank != rank
    out := out.push ⟨"fp-stage", step, dest, #[stride, recv.size, send.size]⟩
    for pair in recv, slot in [:recv.size] do
      out := out.push ⟨"fp-request", step, dest, #[stride, slot, 0, pair.rightRank]⟩
    for pair in send, i in [:send.size] do
      out := out.push ⟨"fp-request", step, dest, #[stride, recv.size + i, 1, pair.leftRank]⟩
    let count := recv.size + send.size
    if count > 0 then
      out := out.push ⟨"fp-retired", step, dest, #[stride, count, count]⟩
    out := out.push ⟨"fp-end", step, dest, #[stride]⟩
    stride := stride * 2
  return out

private def control (decls : Window.Declarations) (c : Window.Obligation)
    (out : Trace) : Except String Trace := do
  let i := c.call.step
  let id := c.call.resource
  match c.call.phase with
  | .expose => return out.push ⟨"rma-open", i, id, #[c.amount * 8, 8]⟩
  | .release => return out.push ⟨"rma-free", i, id, #[1]⟩
  | .fenced rank offset count =>
    let mut events := out
    for (first, size) in Window.Native.chunks offset count do
      events := events.push ⟨"epoch-start", i, id, #[rank, first, size]⟩
      events := events.push ⟨"epoch-end", i, id, #[rank, first, size]⟩
    return events
  | .syncDomain =>
    let some w := Window.windowAt decls id | throw "unknown synchronized Window"
    return out.push ⟨"domain-sync", i, id, #[w.view.region]⟩
  | .acknowledge _ => return out -- Checked at the actual commit below.

private def rightCode : Right → Nat
  | .read => 0
  | .write => 1
  | .accumulate _ => 2

private def memory (d : Protocol.Direct S n) (s : Window.Schedule d ops)
    (decls : Window.Declarations) (controls : Array (Array Window.Obligation))
    (r : Fin n) (i : Nat) (op : MemoryOp) (events : Trace) (boundedHost : Bool) : Except String Trace := do
  let mut out := events
  match op with
  | .alloc v =>
    let shards := Storage.shards d.placement.toHom v.total
    let bytes := Memory.capacity (shards.filter (·.device == r.val))
    out := out.push ⟨"arena", i, v.region, #[bytes / 8, v.shared.toNat]⟩
    if v.shared then
      out := out.push ⟨"map-open", i, v.region, #[bytes, 8]⟩
      out := out.push ⟨"lock", i, v.region, #[]⟩
      out := out.push ⟨"domain-sync", i, v.region, #[v.region]⟩
  | .startRead id v => out := out.push ⟨"stencil-read", i, id, #[v.region]⟩
  | .finishRead id region => out := out.push ⟨"stencil-return", i, id, #[region]⟩
  | .stencil id v .. =>
    let mut deps := #[v.region]
    for j in [1:i+1] do
      let some (.memory (.startRead read _)) := ops[i-j]? | break
      deps := deps.push read
    out := out.push ⟨"task", i, id, deps⟩
  | .launch id v .. => out := out.push ⟨"task", i, id, #[v.region]⟩
  | .awaitTask id =>
    let some v := ops.findSome? (fun op => match op with
      | .memory (.launch k v ..) | .memory (.stencil k v ..) => if k == id then some v else none
      | _ => none) | throw "unknown CPU task"
    let parts := Storage.parts d.placement.toHom v
    let count := ((parts.filter (·.device == r.val)).map (·.bytes.length / 8)).sum
    out := out.push ⟨"task-wait", i, id, #[]⟩
    if v.shared then out := out.push ⟨"domain-sync", i, v.region, #[v.region]⟩
    out := out.push ⟨"task-done", i, id, #[count, v.count]⟩
  | .borrow id w | .lend id w =>
    out := out.push ⟨"window", i, id, #[w.view.region, rightCode w.right, w.right.group?.getD 0]⟩
  | .reclaim id last =>
    if last then
      let some (.lend _ w) := decls[id]?.join | throw "unknown kernel argument"
      if w.view.shared && w.right != .read then
        out := out.push ⟨"domain-sync", i, w.view.region, #[w.view.region]⟩
      for (key, _) in Window.kernelGroup decls id w do out := out.push ⟨"unwindow", i, key, #[]⟩
    out := out.push ⟨"closed-window", i, id, #[last.toNat]⟩
  | .free id =>
    let some (.alloc v) := decls[id]?.join | throw "unknown arena"
    if v.shared then
      out := out.push ⟨"unlock", i, id, #[]⟩
      out := out.push ⟨"map-free", i, id, #[1]⟩
    out := out.push ⟨"arena-free", i, id, #[]⟩
    if boundedHost then out := out.push ⟨"host-release", i, id, #[]⟩
  | _ => pure ()
  for c in controls[i]?.getD #[] do out ← control decls c out
  match op with
  | .shardSum _ dest =>
    out := out.push ⟨"field", i, dest, #[(Target.all.localPids d r).length]⟩
  | .sum id dest | .maximum id dest =>
    let some w := Window.windowAt decls id | throw "unknown reader"
    let count := (w.user.localPids d r).length
    out := out.push ⟨"field", i, dest, #[count]⟩
  | .close id last =>
    if last then
      let some epoch := s.epochs.find? (·.commit == i) | throw "missing Window epoch"
      if epoch.loans.any (·.window.right.group?.isSome) then
        let distributed := epoch.addRows.any (·.backend == .messages)
        let applied := epoch.owners.count r
        let acknowledged := if distributed then epoch.addRows.length else applied
        out := out.push ⟨"committed", i, epoch.group, #[distributed.toNat, applied, acknowledged]⟩
      for loan in epoch.loans do out := out.push ⟨"unwindow", i, loan.id, #[]⟩
    out := out.push ⟨"closed-window", i, id, #[last.toNat]⟩
  | _ => pure ()
  return out

/-- Deterministic part of the actual rank trace. Retirement time is
    checked separately by the ledger and the CPU progress intervals. -/
def body (plan : Protocol.Plan S n) (s : Window.Schedule plan.transport ops)
    (r : Fin n) (boundedHost := false) : Except String Trace := do
  let localPlan := plan.project r
  let mut controls := Array.replicate ops.size #[]
  for c in s.controls r do controls := controls.modify c.call.step (·.push c)
  let decls := Window.declarations ops
  let mut reads : List (Nat × Nat) := []
  let mut fields : List Nat := []
  let mut out := #[RankTrace.Event.mk "workers" 0 0 #[2]]
  for step in localPlan.steps, i in [:localPlan.steps.length] do
    match step with
    | .spawn site _ _ members =>
      out := out.push ⟨"group", i, site, #[]⟩
      for pid in localPlan.pids.filter members.includes do
        out := out.push ⟨"job", i, site, #[pid]⟩
    | .exchange site src _ rows =>
      reads := (site, src) :: reads
      out := out.push ⟨"read-loan", i, site, #[src, reads.countP (·.2 == src)]⟩
      out := requests i site rows out
    | .world (.join site members dest) =>
      out := out.push ⟨"waiting", i, site, #[]⟩
      let users := (localPlan.pids.filter members.includes).mergeSort
      let source := reads.lookup site
      if source.isNone then
        for pid in users do out := out.push ⟨"job-done", i, site, #[pid]⟩
      out := out.push ⟨"field", i, site, #[users.length]⟩
      if let some src := source then
        reads := reads.eraseP (·.1 == site)
        out := out.push ⟨"read-return", i, site, #[src, reads.countP (·.2 == src)]⟩
      out := out.push ⟨"waited", i, site, #[]⟩
      if dest.isSome then fields := site :: fields
      else out := out.push ⟨"drop", i, site, #[1]⟩
    | .fieldAdd dest a b =>
      fields := dest :: fields
      out := out.push ⟨"field-add", i, dest, #[a, b]⟩
      out := out.push ⟨"field", i, dest, #[localPlan.pids.length]⟩
    | .fpField dest a b ty op =>
      fields := dest :: fields
      out := out.push ⟨"fp-field", i, dest, #[a, b, ty.code, op.code]⟩
      out := out.push ⟨"field", i, dest, #[localPlan.pids.length]⟩
    | .fpReduce dest src ty | .reduceMax dest src ty =>
      fields := dest :: fields
      out := out.push ⟨if step matches .reduceMax .. then "max-begin" else "fp-begin", i, dest, #[src, ty.code]⟩
      out := fpRounds i dest r.val localPlan.rounds out
      out := out.push ⟨"field", i, dest, #[(localPlan.pids.contains 0).toNat]⟩
    | .world (.broadcast dest src root) =>
      fields := dest :: fields
      out := out.push ⟨"broadcast", i, dest, #[src, root, (localPlan.ty src).code]⟩
      out := out.push ⟨"field", i, dest, #[localPlan.pids.length]⟩
    | .world (.sum dest _ root) =>
      fields := dest :: fields
      out := out.push ⟨"field", i, dest, #[if r.val == root then 1 else 0]⟩
    | .release site =>
      fields := fields.erase site
      out := out.push ⟨"drop", i, site, #[0]⟩
    | .memory action =>
      if let some dest := action.readDest? then fields := dest :: fields
      if let .shardSum _ dest := action then fields := dest :: fields
      out ← memory plan.transport s decls controls r i action out boundedHost
    | .print _ => continue
  out := out.push ⟨"drain", 0, 0, #[0, 0, 0, 0, fields.length]⟩
  for site in fields.mergeSort do out := out.push ⟨"drop", ops.size, site, #[2]⟩
  return out.push ⟨"joined", 0, 0, #[2, 0]⟩

def rejected : Trace := #[⟨"drain", 0, 0, #[0, 0, 0, 0, 0]⟩]

end LLVOS.Lifetime
