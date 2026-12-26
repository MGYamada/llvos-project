module

public import LLVOS.Host.Placement
public import LLVOS.Lifetime.Combined

public section

namespace LLVOS.Host

open RankTrace (Trace)
variable {n : Nat} {p : CheckedProgram} {outcome : Lifetime.Outcome}

/-- Bind the profiles to the same image, run and shared-memory domain map
    as the resource proof. This also covers coordinated preparation vetoes. -/
structure Attached (life : Lifetime.Run p n outcome) extends RankTrace.Family n where
  sameLaunch : id = life.id
  sameDomains : domains = life.domains
  placement : Placement domains events

def attach (life : Lifetime.Run p n outcome) (family : RankTrace.Family n) :
    Except String (Attached life) := do
  let .isTrue launch := decEq family.id life.id
    | throw "host and lifetime traces belong to different runs"
  let .isTrue topology := decEq family.domains life.domains
    | throw "host and lifetime traces have different domain maps"
  let placement ← certify p.program.needsDomains family.domains family.events
  return ⟨family, launch, topology, placement⟩

open Lifetime in
/-- The per-host ledger counts balance for both a successful launch and a
    veto. Resource IDs are scoped to ranks even if two ranks use the same ID. -/
theorem Attached.balanced {life : Lifetime.Run p n outcome} (a : Attached life)
    (b : Fin a.placement.boots.length) (key : Key) :
    let rs : List (Fin n) := a.placement.ranks.fiber b
    let counts := fun kind => (rs.map fun r =>
      ((changes (life.events r)).filterMap kind).count key).sum
    counts takeKey = counts giveKey := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  exact (life.evidence.safe r).balanced key

open Lifetime in
theorem Attached.rejected {life : Lifetime.Run p n .rejected} (a : Attached life) :
    let hosts := a.placement.hosts
    (∃ r s, (hosts r).boot ≠ (hosts s).boot ∧ votes (life.events r) = [(0, 0)]) ∧
    ∀ r, observed (life.events r) = [.init, .drain, .finalize, .close] ∧
      World.trace .cold (observed (life.events r)) = some .closed ∧
      replay [] (changes (life.events r)) = some [] := by
  obtain ⟨⟨r, veto⟩, all⟩ := life.evidence.rejection
  obtain ⟨x, y, diff⟩ := a.placement.separated
  refine ⟨?_, fun i => ⟨(all i).2.1, (all i).2.2, (life.evidence.safe i).clean⟩⟩
  by_cases same : (a.placement.hosts r).boot = (a.placement.hosts x).boot
  · exact ⟨r, y, fun eq => diff (same.symm.trans eq), veto⟩
  · exact ⟨r, x, same, veto⟩

/-- A direct load or store must refer to memory in the same kernel.
    Window replay checks the actual shared query and its local rank. -/
@[expose] def permitted (hosts : Fin n → Profile) (r : Fin n) (e : RankTrace.Event) : Bool :=
  if e.kind == "load" || e.kind == "store" then
    match e.args[0]? with
    | some owner =>
      if h : owner < n then (hosts r).boot == (hosts ⟨owner, h⟩).boot else false
    | none => false
  else true

def DirectAccess (hosts : Fin n → Profile) (windows : Fin n → Trace) : Prop :=
  ∀ r, ∀ e ∈ (windows r).toList, permitted hosts r e = true

def checkAccess (hosts : Fin n → Profile) (windows : Fin n → Trace) :
    Except String (PLift (DirectAccess hosts windows)) := do
  if ok : ∀ r ∈ List.finRange n, ∀ e ∈ (windows r).toList, permitted hosts r e = true then
    return ⟨fun r => ok r (List.mem_finRange r)⟩
  else throw "direct access outside the recorded host"

structure Run (p : CheckedProgram) (n : Nat) where
  full : CombinedTrace.FullRun p n
  topology : Attached full.lifetime
  accesses : DirectAccess topology.placement.hosts full.windows.events

def readRun (p : CheckedProgram) (n : Nat) (directory : System.FilePath) : IO (Run p n) := do
  let full ← CombinedTrace.readFullRun p n directory
  let family ← RankTrace.readFamily p n .host directory
  let topology ← IO.ofExcept (attach full.lifetime family)
  let localOnly ← IO.ofExcept (checkAccess topology.placement.hosts full.windows.events)
  return ⟨full, topology, localOnly.down⟩

theorem Run.mapped (run : Run p n) (a b : Fin n) {e : RankTrace.Event}
    (seen : e ∈ (run.full.windows.events a).toList)
    (direct : e.kind = "load" ∨ e.kind = "store") (target : e.args[0]? = some b.val) :
    (run.topology.placement.hosts a).boot = (run.topology.placement.hosts b).boot := by
  have allowed := run.accesses a e seen
  rcases direct with h | h <;> simpa [permitted, h, target, b.isLt] using allowed

open Protocol.Native in
theorem Run.crossing (run : Run p n) (a b : Fin n)
    (remote : (run.topology.placement.hosts a).boot ≠ (run.topology.placement.hosts b).boot) :
    let flow := run.full.protocol.events
    let windows := run.full.windows.events
    sendQueue (flow a) b.val = recvQueue (flow b) a.val ∧
    (completed (flow b) a.val).Perm (sent (flow a) b.val) ∧
    ((completed (flow b) a.val).mergeSort byIssue).map Packet.header = posted (flow b) a.val ∧
    Window.Native.packets (windows a) "send" b = Window.Native.packets (windows b) "recv" a ∧
    calls (flow a) = calls (flow b) ∧
    Lifetime.observed (run.full.lifetime.events a) =
      Lifetime.observed (run.full.lifetime.events b) := by
  have aligned := run.full.protocol.evidence.aligned
  exact ⟨aligned.fifo a b (fun eq => remote (eq ▸ rfl)), aligned.delivery a b,
    aligned.statuses a b, run.full.windows.evidence.verified.projection.fifo a b, aligned.agreement a b,
    run.full.lifetime.evidence.agreement a b⟩

open Protocol.Native in
/-- A logical exchange crossing the two composed placements has a real
    remote arrival, with the original published value and unique endpoints. -/
theorem Run.exchange (run : Run p n) {step ticket src : Nat} {dir : Direction}
    (op : p.program.ops[step]? = some (.exchange ticket src dir)) :
    let tr := run.full.protocol
    let d := tr.evidence.plan.transport
    let place := run.topology.placement
    ∃ flow, tr.evidence.plan.steps[step]? = some (.exchange ticket src dir flow) ∧
      ∀ x, place.locate d x ≠ place.locate d (flow.target x) →
        (d.channel flow x).sendRank = some (d.rank (flow.target x)) ∧
        (d.channel flow (flow.target x)).recvRank = some (d.rank x) ∧
        (routed d flow tr.evidence.inputs src (flow.target x)).remote = true ∧
        ExchangeAt tr.evidence.plan tr.evidence.inputs tr.events ticket src flow (flow.target x) := by
  obtain ⟨flow, plan, _, arrived⟩ := run.full.protocol.evidence.exchange op
  refine ⟨flow, plan, ?_⟩
  intro x ne
  let d := run.full.protocol.evidence.plan.transport
  have pair := run.topology.placement.remote d flow x ne
  refine ⟨pair.1, pair.2, ?_, arrived _⟩
  have ranks : d.rank x ≠ d.rank (flow.target x) := by
    intro eq
    exact ne (congrArg (fun r => (run.topology.placement.hosts r).boot)
      ((d.rank_eq_iff _ _).mp eq))
  have source : flow.source (flow.target x) = x := flow.receive_send x
  simp only [routed, source, bne_iff_ne]
  exact ranks

open Protocol.Native in
/-- Regroup the observed PID/value terms and the actual rank partials by
    kernel. This equality makes no assumption about MPI's reduction tree. -/
theorem Run.reduction (run : Run p n) {step dest src : Nat}
    (op : p.program.ops[step]? = some (.reduce dest src)) :
    let tr := run.full.protocol
    let plan := tr.evidence.plan
    let inputs := tr.evidence.inputs
    let place := run.topology.placement
    let batches := place.batches fun r => partials (tr.events r) dest
    (place.batches fun r => terms (tr.events r) dest).flatten.Perm
        ((ids plan).map fun pid => (pid, valueAt inputs src pid)) ∧
      CoTangent.pullbackCopy (batches.map CoTangent.pullbackCopy) = logicalSum plan inputs src ∧
      ∃ root, plan.transport.index root = 0 ∧ located tr.events "root" dest =
        [(plan.transport.rank root, 0, logicalSum plan inputs src)] := by
  obtain ⟨root, step, zero, _, value, _⟩ := run.full.protocol.evidence.reduce op
  have mem := List.mem_of_getElem? step
  have acc := run.full.protocol.evidence.accounted
  refine ⟨(run.topology.placement.regroup _).trans (acc.terms mem), ?_, root, zero, value⟩
  exact (CoTangent.i64_regroup _ _ (run.topology.placement.regroup _)).trans
    (acc.partials_sum mem)

open Window Window.Native in
/-- For a physical word, the observed receipt keys at the owner's host
    cover the logical contributions exactly once. Other hosts have no
    receipts for this word, even if their own arenas reuse this offset. -/
theorem Run.owner (run : Run p n) (r : Fin n) (offset : Nat) {region total i : Nat}
    (size : extent (declarations p.program.ops) region = some total)
    (loc : (Storage.cells (Storage.shards
      run.full.windows.evidence.plan.transport.placement.toHom total))[i]? = some (r.val, offset)) :
    let place := run.topology.placement
    let w := run.full.windows
    let source := logicalKeys p.program.ops (ids w.evidence.plan.transport) region i
    let keys := fun s => (receipts w.events s).flatMap (Receipt.deliver region p.program.ops.size offset)
    let delivered := place.atRank keys r
    (delivered (place.host r)).Nodup ∧ (delivered (place.host r)).Perm source ∧
      (∀ b, place.host r ≠ b → delivered b = []) ∧
      CoTangent.pullbackCopy ((Window.Native.decode w.events).deltasAt region p.program.ops.size
        (r.val, offset)) = sumKeys (valueOf w.evidence.inputs) source := by
  obtain ⟨unique, complete, value⟩ := run.full.windows.evidence.refines r offset size loc
  dsimp only
  rw [Placement.atRank_eq, ite_eq_left rfl]
  exact ⟨unique, complete, fun b other => by rw [Placement.atRank_eq, ite_eq_right other], value⟩

theorem Run.shutdown (run : Run p n) :
    let hosts := run.topology.placement.hosts
    let life := run.full.lifetime.events
    ∃ a b, (hosts a).boot ≠ (hosts b).boot ∧
      ∀ r, World.trace .cold ((Lifetime.before (life r)).filterMap Lifetime.abstractEvent) =
          some (.draining 0) ∧
        Lifetime.replay [] ((Lifetime.before (life r)).flatMap (Lifetime.changesOf (life r))) =
          some [⟨.jit, []⟩] ∧
        (life r).toList = Lifetime.before (life r) ++ Lifetime.suffix true := by
  obtain ⟨a, b, ne⟩ := run.topology.placement.separated
  exact ⟨a, b, ne, run.full.lifetime.evidence.quiescent⟩

/-- Count only observed inter-host sends and the active RMA origin.
    Collective implementation traffic is deliberately excluded. -/
private def across (hosts : Fin n → Profile) (streams : Fin n → Trace)
    (kind : String) (index : Nat) : Nat := Id.run do
  let mut count := 0
  for r in List.finRange n do
    for e in streams r do
      if e.kind != kind then continue
      if let some peer := e.args[index]? then
        if h : peer < n then
          if (hosts r).boot != (hosts ⟨peer, h⟩).boot then count := count + 1
  return count

def verifyDirectory (p : CheckedProgram) (n : Nat) (directory : System.FilePath) :
    IO String := do
  let run ← readRun p n directory
  let hosts := run.topology.placement.hosts
  let exchanges := across hosts run.full.protocol.events "isend" 4
  let windows := across hosts run.full.windows.events
  return s!"verified {n} ranks on {run.topology.placement.boots.length} hosts, cross-host exchange sends {exchanges}, " ++
    s!"Window sends {windows "send" 0}, Gets {windows "get" 0}, Puts {windows "put" 0}, " ++
    s!"{n} finalizations"

structure Rejection (p : CheckedProgram) (n : Nat) where
  lifetime : Lifetime.Run p n .rejected
  topology : Attached lifetime

def readRejection (p : CheckedProgram) (n : Nat) (directory : System.FilePath) :
    IO (Rejection p n) := do
  let life ← Lifetime.readRun p n directory .rejected
  let family ← RankTrace.readFamily p n .host directory
  let topology ← IO.ofExcept (attach life family)
  RankTrace.checkVetoHeaders p n life.id life.domains directory
  return ⟨life, topology⟩

def verifyRejection (p : CheckedProgram) (n : Nat) (directory : System.FilePath) :
    IO String := do
  let refused ← readRejection p n directory
  return s!"verified coordinated rejection on {n} ranks across " ++
    s!"{refused.topology.placement.boots.length} hosts, {n} finalizations"

end LLVOS.Host
