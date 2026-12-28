module

public import LLVOS.Trace

public section

namespace LLVOS.RankTrace

inductive Kind where
  | window | protocol | lifetime | host
  deriving DecidableEq

def Kind.header : Kind → String
  | .window => "LLVOS_WINDOW_TRACE"
  | .protocol => "LLVOS_PROTOCOL_TRACE"
  | .lifetime => "LLVOS_LIFETIME_TRACE"
  | .host => "LLVOS_HOST_TRACE"

def Kind.suffix : Kind → String
  | .window => ".llvtrace"
  | .protocol => ".llvproto"
  | .lifetime => ".llvlife"
  | .host => ".llvhost"

/-- Keep incompatible adapter generations separate even when two trace
    families carry the same numeric run identifier. -/
structure LaunchId where
  run : Nat
  version : Nat
  deriving DecidableEq

structure Family (n : Nat) where
  id : LaunchId
  domains : Array Nat
  events : Fin n → Trace

private structure Capture where
  run : Nat
  version : Nat
  domains : Array Nat
  events : Trace

/-- New instructions never occurred in archived adapter images. -/
private def legacyOp : Op → Bool
  | .spawn .. | .exchange .. | .wait .. | .reduce .. | .print .. | .release .. => true
  | .memory action =>
    match action with
    | .alloc .. | .launch .. | .awaitTask .. | .borrow .. | .sum .. | .put ..
    | .add .. | .close .. | .free .. => true
    | _ => false
  | _ => false

private def integerWorker (worker : Worker) : Bool :=
  worker.input == .i64 && worker.output == .i64 && worker.body.all fun step =>
    step matches .binary ..

private def images (p : CheckedProgram) (legacyWindow : Bool) : List (Nat × String) :=
  let newest := [(CheckedProgram.imageVersion, p.encode)]
  if p.program.needsV9 then newest else
  let newest := newest ++ [(8, p.imageV8)]
  if p.program.workers.any (·.graph?.isSome) then newest else
  let newest := newest ++ [(7, p.imageV7)]
  let recent := p.program.ops.any fun op => match op with
    | .broadcast .. => true
    | .memory (.alloc v) => v.ty.isFloat
    | _ => false
  if recent then newest else
  let typed := newest ++ [(6, p.imageV6)]
  let integer := p.program.workers.all integerWorker && p.program.ops.all fun op =>
    match op with
    | .fpField .. | .fpReduce .. => false
    | _ => true
  if !integer then typed else
  let current := typed ++ [(5, p.imageV5)]
  let legacy := p.program.ops.all legacyOp && p.program.workers.all fun worker =>
    worker.body.all fun step => match step with
      | .binary op .. => [Binary.add, .sub, .mul, .and, .or, .xor].contains op
      | _ => false
  if !legacy then current else
  let grid := current ++ [(4, p.imageV4)]
  match p.program.layout with
  | .grid .. => grid
  | _ => grid ++ [(3, p.imageV3)] ++
      (if legacyWindow && p.program.launch?.isNone then [(2, p.windowImageV2)] else [])

private def parseCapture (kind : Kind) (accepted : List (Nat × String)) (n rank : Nat)
    (text : String) (veto := false) :
    Except String Capture := do
  let header :: topology :: embedded :: lines := text.splitOn "\n"
    | throw "missing trace header"
  let [name, "1", size, r, id] := header.splitOn " "
    | throw "unknown trace format or version"
  unless name == kind.header do throw "wrong trace kind"
  unless size == toString n && r == toString rank do throw "wrong rank or world size"
  let some run := decimalNat? id | throw "invalid run ID"
  if run == 0 || run ≥ 2^64 then throw "invalid run ID"
  let some (version, _) := accepted.find? (·.2 == embedded) | throw "different program image"
  let domains : Array Nat ← Lean.fromJson? (← Lean.Json.parse topology)
  if veto then
    unless lines == [""] do throw "unexpected protocol activity or completion after a veto"
    return ⟨run, version, domains, #[]⟩
  let "" :: "end" :: reversed := lines.reverse | throw "missing finalization marker"
  let mut events := #[]
  for line in reversed.reverse do
    let e ← (Event.parse line).mapError (fun why => s!"event {events.size} {why}")
    events := events.push e
  return ⟨run, version, domains, events⟩

def checkDomains (shared : Bool) (n : Nat) (domains : Array Nat) : Except String Unit := do
  unless domains.size == (if shared then n else 0) do throw "invalid shared-domain map length"
  for leader in domains, i in [:domains.size] do
    unless leader ≤ i && domains[leader]? == some leader do throw s!"invalid domain leader at rank {i}"

private def assemble (n : Nat) (captures : Array Capture) : Except String (Family n) := do
  let some first := captures[0]? | throw "no traces"
  let .isTrue h := decEq captures.size n | throw "incomplete rank family"
  for c in captures, i in [:n] do
    unless c.run == first.run do throw s!"rank {i} belongs to a different run"
    unless c.domains == first.domains do throw s!"rank {i} has a different domain map"
    unless c.version == first.version do throw s!"rank {i} has a different image version"
  return ⟨⟨first.run, first.version⟩, first.domains, fun r => (captures[r.val]'(by omega)).events⟩

def readImages (accepted : List (Nat × String)) (n : Nat) (kind : Kind) (directory : System.FilePath)
    (veto := false) : IO (Family n) := do
  unless 0 < n && n ≤ 2147483647 do throw (IO.userError "invalid MPI world size")
  let files := (← directory.readDir).filter (·.fileName.endsWith kind.suffix)
  unless files.size == n do
    throw (IO.userError s!"expected {n} rank traces, found {files.size}")
  let mut captures := #[]
  for rank in [:n] do
    let text ← IO.FS.readFile (directory / s!"rank-{rank}{kind.suffix}")
    let c ← IO.ofExcept ((parseCapture kind accepted n rank text veto).mapError fun why => s!"rank {rank} {why}")
    captures := captures.push c
  IO.ofExcept (assemble n captures)

/-- Require a complete family of rank traces for one image and one launch. -/
def readFamily (p : CheckedProgram) (n : Nat) (kind : Kind) (directory : System.FilePath)
    (allowLegacy := true) : IO (Family n) := do
  -- A coordinated rejection can precede successful layout binding.
  unless kind == .lifetime || kind == .host do discard <| IO.ofExcept (p.program.checkLaunch n)
  readImages (images p (allowLegacy && kind == .window)) n kind directory

/-- Optional data-plane recorders write just their headers when preparation
    fails. A partial family, another launch or any data event is inconsistent
    with the rejection. Binding the PID layout may itself have failed. -/
def checkVetoHeaders (p : CheckedProgram) (n : Nat) (id : LaunchId) (domains : Array Nat)
    (directory : System.FilePath) : IO Unit := do
  let files ← directory.readDir
  let accepted := images p false
  for kind in [Kind.protocol, Kind.window] do
    let found := files.filter (·.fileName.endsWith kind.suffix)
    if found.isEmpty then continue
    unless found.size == n do throw (IO.userError s!"incomplete {kind.header} family after veto")
    for rank in [:n] do
      let text ← IO.FS.readFile (directory / s!"rank-{rank}{kind.suffix}")
      let c ← IO.ofExcept ((parseCapture kind accepted n rank text true).mapError
        fun why => s!"{kind.header} rank {rank} {why}")
      unless c.run == id.run && c.version == id.version && c.domains == domains do
        throw (IO.userError s!"{kind.header} rank {rank} belongs to another launch or domain map")

end LLVOS.RankTrace
