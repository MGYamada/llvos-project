module

public import LLVOS.Control.Reference
public import LLVOS.Control.Specialize
public import LLVOS.Control.Template
public import LLVOS.Host.VerifyTrace

public section

namespace LLVOS.Control.Replay

open RankTrace (Trace Family)

inductive Mode where
  | protocol | windows | both | full | lifetime | rejected | hosts | hostsRejected
  deriving DecidableEq

private def Mode.first : Mode → RankTrace.Kind
  | .lifetime | .rejected | .hostsRejected => .lifetime
  | .windows => .window
  | _ => .protocol

/-- Older ABI 8 runs could record a single block as a control graph.
    This hint only selects the representation of the checked source.
    readImages still checks the full image of every rank and stream. -/
def Mode.recordedGraph (mode : Mode) (directory : System.FilePath) : IO Bool := do
  let path := directory / s!"rank-0{mode.first.suffix}"
  unless ← path.pathExists do return false
  IO.FS.withFile path .read fun h => do
    discard h.getLine
    discard h.getLine
    let marker := "{\"control\":".toUTF8
    return (← h.read marker.size.toUSize) == marker

private def images (p : Checked) (invocation : Option Invocation) : List (Nat × String) :=
  if let some i := invocation then [(i.template.version, i.encode)]
  else
    let current := [(CheckedProgram.imageVersion, p.code.encode)]
    if p.needsV9 then current else current ++ [(8, p.code.encodeAt 8)]

private def family (accepted : List (Nat × String)) (n : Nat) (dir : System.FilePath)
    (kind : RankTrace.Kind) (veto := false) : IO (Family n) :=
  RankTrace.readImages accepted n kind dir veto

private def same (x y : Family n) : IO Unit := do
  unless x.id == y.id do throw (IO.userError "traces belong to different runs")
  unless x.domains == y.domains do throw (IO.userError "traces have different domain maps")

def isControl (e : RankTrace.Event) := e.kind.startsWith "flow-"

/-- A recorded choice, edge, read or receipt must occur at the original
    point relative to data events. Equal values on successive iterations
    cannot stand in for one another. Independent ranks have no total clock. -/
def ordered (actual : Trace) (lifetime := false) : Except String Unit := do
  let mut lower := 0
  let mut active := !lifetime
  for e in actual do
    if lifetime then
      if e.kind == "workers" then
        active := true
        continue
      if e.kind == "drain" then active := false
      unless active do
        if isControl e then throw s!"{e.kind} outside the lifetime of the runtime"
        continue
    -- Control events at position k precede all data events at k.
    let key := 2 * e.step + (if isControl e then 0 else 1)
    unless key ≥ lower do throw s!"{e.kind} out of order at step {e.step}"
    lower := key

def predicted (run : Reference.Run) (rank : Nat) : Except String Trace :=
  (run.events[rank]?).elim (.error "missing reference rank") .ok

structure Matched (run : Reference.Run) (raw : Family n) where
  data : LLVOS.Protocol.Native.Run run.path n
  selected : ∀ r, predicted run r.val = .ok ((raw.events r).filter isControl)
  observed : ∀ r, data.events r = (raw.events r).filter (!isControl ·)
  id : data.id = raw.id
  domains : data.domains = raw.domains

def protocol (run : Reference.Run) (raw : Family n) : Except String (Matched run raw) := do
  for r in List.finRange n do
    (ordered (raw.events r)).mapError fun msg => s!"rank {r.val}: {msg}"
  let edges ← RankTrace.compareRanks (fun r => predicted run r.val)
    (fun r => (raw.events r).filter isControl)
  let rows := Array.ofFn (fun r => (raw.events r).filter (!isControl ·))
  let streams := fun r : Fin n => rows[r.val]'(by simp [rows])
  let proof ← LLVOS.Protocol.Native.certify run.path streams
  return ⟨⟨{raw with events := streams}, proof⟩, edges.down,
    fun r => by simp [streams, rows], rfl, rfl⟩

theorem Matched.agreement {run : Reference.Run} {raw : Family n} (h : Matched run raw)
    (a b : Fin n) (ne : a ≠ b) :
    let plan := h.data.evidence.plan
    let xs := (raw.events a).filter (!isControl ·)
    let ys := (raw.events b).filter (!isControl ·)
    (plan.project a).steps.map LLVOS.Protocol.Step.erase = run.path.program.ops.toList ∧
    LLVOS.Protocol.Native.calls xs = LLVOS.Protocol.Native.calls ys ∧
    LLVOS.Protocol.Native.sendQueue xs b.val = LLVOS.Protocol.Native.recvQueue ys a.val ∧
    (LLVOS.Protocol.Native.completed ys a.val).Perm (LLVOS.Protocol.Native.sent xs b.val) := by
  dsimp only
  rw [← h.observed a, ← h.observed b]
  let ev := h.data.evidence
  exact ⟨LLVOS.Protocol.erase_project run.path ev.plan ev.bound a, ev.aligned.agreement a b,
    ev.aligned.fifo a b ne, ev.aligned.delivery a b⟩

private def life (path : CheckedProgram) (f : Family n) (outcome : Lifetime.Outcome) :
    IO (Lifetime.Run path n outcome) := do
  return ⟨f, ← IO.ofExcept (Lifetime.certify path outcome f.domains f.events f.id.version)⟩

def privateOp (e : RankTrace.Event) := e.kind == "flow-local"

structure Active (run : Reference.Run) (raw : Family n) where
  data : Lifetime.Run run.path n .success
  selected : ∀ r, (predicted run r.val).map (·.filter privateOp) =
    .ok ((raw.events r).filter privateOp)
  observed : ∀ r, data.events r = (raw.events r).filter (!privateOp ·)

theorem Matched.private_agreement {run : Reference.Run} {protocol life : Family n}
    (h : Matched run protocol) (l : Active run life) (r : Fin n) :
    ((protocol.events r).filter isControl).filter privateOp = (life.events r).filter privateOp := by
  have same := l.selected r
  rw [h.selected] at same
  exact Except.ok.inj same

private def activeLife (run : Reference.Run) (f : Family n) : IO (Active run f) := do
  let events ← IO.ofExcept (RankTrace.compareRanks
    (fun r => (predicted run r.val).map (·.filter privateOp))
    (fun r => (f.events r).filter privateOp))
  for r in List.finRange n do
    IO.ofExcept ((ordered (f.events r) true).mapError fun msg => s!"rank {r.val}: {msg}")
  let rows := Array.ofFn (fun r => (f.events r).filter (!privateOp ·))
  let streams := fun r : Fin n => rows[r.val]'(by simp [rows])
  let proof ← IO.ofExcept (Lifetime.certify run.path .success f.domains streams f.id.version)
  return ⟨⟨{f with events := streams}, proof⟩, events.down, fun r => by simp [streams, rows]⟩

private def veto (p : Checked) (accepted : List (Nat × String)) (n : Nat)
    (directory : System.FilePath) (hosts : Bool) : IO String := do
  -- Preparation can fail before placement or any branch was evaluated.
  let base := p.program
  let policy := if p.code.usesShared then some {base.policy with discover? := some true} else base.launch?
  let empty ← IO.ofExcept ({base with ops := #[], launch? := policy} : Program).check
  let f ← family accepted n directory .lifetime
  let lifetime ← life empty f .rejected
  let files ← directory.readDir
  for kind in [RankTrace.Kind.window, .protocol] do
    if files.any (·.fileName.endsWith kind.suffix) then same f (← family accepted n directory kind true)
  if hosts then discard <| IO.ofExcept (Host.attach lifetime (← family accepted n directory .host))
  return s!"verified coordinated rejection on {n} ranks, {n} finalizations"

def verify (p : Checked) (n : Nat) (directory : System.FilePath) (mode : Mode)
    (invocation : Option Invocation := none) : IO String := do
  let accepted := images p invocation
  if mode == .rejected || mode == .hostsRejected then
    return ← veto p accepted n directory (mode == .hostsRejected)
  let f ← family accepted n directory mode.first
  let run ← IO.ofExcept (Reference.run p n)
  -- Recheck the prospective storage budget for every feasible branch.
  discard <| IO.ofExcept (project p n 0 f.domains)
  if mode == .lifetime then
    discard <| activeLife run f
    return s!"verified success on {n} ranks, {n} finalizations"
  if mode == .windows then
    discard <| IO.ofExcept (Window.Native.certify run.path f.domains f.events)
    return s!"verified {n} ranks on the selected path"
  let matched ← IO.ofExcept (protocol run f)
  if mode == .protocol then return s!"verified control and process protocol on {n} ranks"
  let w ← family accepted n directory .window
  let evidence ← IO.ofExcept (Window.Native.certify run.path w.domains w.events w.id.version)
  let linked ← CombinedTrace.combine matched.data ⟨w.id, w.domains, w.events, evidence⟩
  if mode == .both then return s!"verified both protocols on {n} ranks, control path matched"
  let l ← family accepted n directory .lifetime
  let full ← CombinedTrace.withLifetime linked (← activeLife run l).data
  if mode == .hosts then
    let attached ← IO.ofExcept (Host.attach full.lifetime (← family accepted n directory .host))
    discard <| IO.ofExcept (Host.checkAccess attached.placement.hosts w.events)
  return s!"verified both protocols and lifetimes on {n} ranks, control path matched"

end LLVOS.Control.Replay
