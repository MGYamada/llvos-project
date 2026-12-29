module

public import LLVOS.Storage
public import LLVOS.RankTrace
public import LLVOS.Window.Receipt

public section

namespace LLVOS.Window.Native

/-- Tie the comparison to the same placement, checked schedule and input
    snapshots obtained from this program. Callers cannot substitute a
    different schedule or choose the snapshot values after the fact. -/
structure CheckedTrace (p : CheckedProgram) {n : Nat} (domains : Array Nat)
    (actual : Fin n → Trace) (version := CheckedProgram.imageVersion) where
  plan : Protocol.Plan (Protocol.system n p.program.layout) n
  schedule : Schedule plan.transport p.program.ops
  inputs : Reference.WindowInputs
  bound : Protocol.bind p n = .ok plan
  planned : ∃ cmds, Storage.commands p plan.transport domains version = .ok (cmds, schedule)
  interpreted : Reference.windowInputs p n = .ok inputs
  verified : Verified schedule inputs domains actual

def certify (p : CheckedProgram) {n : Nat} (domains : Array Nat) (actual : Fin n → Trace)
    (version := CheckedProgram.imageVersion) : Except String (CheckedTrace p domains actual version) := do
  RankTrace.checkDomains p.program.needsDomains n domains
  match bound : Protocol.bind p n with
  | .error why => throw why
  | .ok plan =>
    match planned : Storage.commands p plan.transport domains version with
    | .error why => throw why
    | .ok (cmds, schedule) =>
      match interpreted : Reference.windowInputs p n with
      | .error why => throw why
      | .ok inputs =>
        let evidence ← verify schedule inputs domains actual
        return ⟨plan, schedule, inputs, bound, ⟨cmds, planned⟩, interpreted, evidence.down⟩

/-- Every logical contribution arrives once. Integer increments also sum
    modulo 2^64. Floating updates obey Covers.floating_update instead. -/
theorem CheckedTrace.refines {p n domains version} {actual : Fin n → Trace}
    (run : CheckedTrace p domains actual version) (r : Fin n) (offset : Nat) {region total i : Nat}
    (size : extent (declarations p.program.ops) region = some total)
    (loc : (Storage.cells (Storage.shards run.plan.transport.placement.toHom total))[i]? =
      some (r.val, offset)) :
    let source := logicalKeys p.program.ops (ids run.plan.transport) region i
    let received := (receipts actual r).flatMap (Receipt.deliver region p.program.ops.size offset)
    received.Nodup ∧ received.Perm source ∧
      (IntegerRegion run.schedule region →
        CoTangent.pullbackCopy ((decode actual).deltasAt region p.program.ops.size (r.val, offset)) =
          sumKeys (valueOf run.inputs) source) := by
  dsimp only
  rw [run.verified.delivery.keys]
  exact ⟨run.schedule.received_nodup .., run.schedule.source_delivery size loc,
    fun integer => run.verified.coverage.source_delta size integer loc⟩

structure Run (p : CheckedProgram) (n : Nat) where
  id : RankTrace.LaunchId
  domains : Array Nat
  events : Fin n → Trace
  evidence : CheckedTrace p domains events id.version

/-- Replay a successful MPI run from an explicitly selected directory. -/
def readRun (p : CheckedProgram) (n : Nat) (directory : System.FilePath)
    (allowLegacy := true) : IO (Run p n) := do
  let family ← RankTrace.readFamily p n .window directory allowLegacy
  let cert ← IO.ofExcept (certify p family.domains family.events family.id.version)
  return ⟨family.id, family.domains, family.events, cert⟩

def verifyDirectory (p : CheckedProgram) (n : Nat) (directory : System.FilePath) : IO String := do
  let run ← readRun p n directory
  let mut total := 0
  let mut writes := 0
  let mut snapshots := 0
  for r in List.finRange n do
    let events := run.events r
    total := total + events.size
    for e in events do
      if e.kind == "apply" then writes := writes + 1
      if e.kind == "snapshot" then snapshots := snapshots + 1
  return s!"verified {n} ranks, {total} events, {snapshots} snapshots, {writes} owner updates"

end LLVOS.Window.Native
