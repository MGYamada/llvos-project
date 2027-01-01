module

public import LLVOS.Toolchain
public import LLVOS.Control.Specialize

/-! A display projection of a checked program. Source names are advisory.
    Site IDs, control edges, layouts and loans come from the checked image.
    A rank prediction uses the same launch checks as offline IR emission. -/

namespace LLVOS.Inspect
open Lean

private structure Parameter where
  name : String
  type : String
  minimum : Nat
  value : Option Nat
  deriving ToJson

private structure Prediction where
  size : Nat
  rank : Nat
  nodes : Nat
  pids : List Nat
  deriving ToJson

private structure Block where
  id : Nat
  successors : Array Nat
  deriving ToJson

private structure Region where
  block : Nat
  id : Nat
  element : ScalarType
  count : Option Nat
  shared : Bool
  deriving ToJson

private structure Loan where
  block : Nat
  site : Nat
  region : Nat
  access : String
  first : Nat
  count : Option Nat
  borrower : Option Target := none
  route : Option Route := none
  offsetRegister : Option Nat := none
  windowCount : Option Nat := none
  deriving ToJson

private structure Signature where
  name : Option String
  params : Array SliceParam
  uniform : Array ScalarType
  deriving ToJson

private structure Call where
  block : Nat
  site : Nat
  operation : String
  worker : Option Nat
  line : Option Nat
  functions : Array String
  pids : Option (List Nat)
  kernel : Option Signature := none
  indexOrigin : Option String := none
  argumentSources : Array String := #[]
  deriving ToJson

private def argumentSource : Element → String
  | .neighbors => "neighbors" | .left => "left" | .right => "right"
  | .element => "element" | .output => "output" | .index => "index"
  | .literal _ => "literal" | .uniform _ => "uniform"

private structure Function where
  id : Nat
  name : Option String
  inputs : Array ScalarType
  output : ScalarType
  deriving ToJson

private structure Kernel where
  name : String
  before : Nat
  after : Option Nat
  pipelineApplied : Bool
  inlinedInto : Array String
  deriving FromJson, ToJson

private structure Observation where
  version : Nat
  size : Nat
  rank : Nat
  domains : Array Nat
  policy : String
  pipeline : String
  functions : Array Kernel
  deriving FromJson, ToJson

private structure Report where
  version : Nat := 1
  format : String
  containerVersion : Option Nat
  locations : String
  kind : String
  abi : Nat
  generation : Nat := ABI.generation
  runtime : Nat := ABI.runtime
  trace : Nat := ABI.trace
  policy : String
  layout : Layout
  parameter : Option Parameter
  parameters : Array Parameter
  extents : Array (Nat × String)
  prediction : Option Prediction
  observation : Option Observation := none
  workers : Array Function := #[]
  blocks : Array Block := #[]
  calls : Array Call := #[]
  regions : Array Region := #[]
  loans : Array Loan := #[]
  deriving ToJson

private structure Graph where
  kind : String
  program : Program
  blocks : Array Control.Block
  parameters : Array Parameter := #[]
  extents : Array (Nat × String) := #[]
  prediction : Option Prediction := none
  images : Unit → List String := fun _ => []

private def parametersOf (t : Control.Template) (values : Array Nat := #[]) : Array Parameter :=
  t.parameters.mapIdx fun i p => ⟨p.name, p.type, t.bounds[i]!.minimum, values[i]?⟩

private def extentsOf (t : Control.Template) : Array (Nat × String) :=
  t.extents.map fun (region, i) => (region, t.parameters[i]!.name)

private def graph (d : Toolchain.Document) (args : Array String)
    (rank? : Option (Nat × Nat)) (domains : Array Nat) : IO Graph := do
  -- Never expose the shape checker's internal extent in the report.
  -- Use the tags on the template, even when a fixed size equals the limit.
  if let .template t _ := d.input then
    if !t.parameters.isEmpty && args.isEmpty && rank?.isNone then
      let p ← IO.ofExcept ((t.instantiate t.maximums none).check false)
      return {
        kind := "template", program := p.program, blocks := p.code.blocks
        parameters := parametersOf t, extents := extentsOf t }
  let setting := fun key => if rank?.isSome then IO.getEnv key else pure none
  let input ← IO.ofExcept (d.input.prepare args (← setting "LLVOS_PLACEMENT")
    (← setting "LLVOS_HOST_LIMIT_BYTES") (← setting "LLVOS_WINDOW_DISABLE"))
  let predict := fun (layout : Layout) (f : Nat → Nat → Except String (List Nat)) => do
    let some (n, rank) := rank? | return none
    let pids ← IO.ofExcept (f n rank)
    return some (Prediction.mk n rank (layout.size n) pids)
  match input with
  | .llvm .. => throw <| IO.userError "--inspect requires a distributed program with @boot"
  | .llo p =>
    let prediction ← predict p.program.layout fun n rank => do
      let plan ← Protocol.bind p n
      if h : rank < n then
        discard <| Storage.commands p plan.transport domains
        return (plan.project ⟨rank, h⟩).pids
      throw s!"rank {rank} outside MPI world of size {n}"
    let block : Control.Block := { actions := p.program.ops.map Control.Action.resource }
    let images := fun _ => [p.encode]
    return { kind := "straight-line", program := p.program, blocks := #[block], prediction, images }
  | .control p invocation =>
    let prediction ← predict p.code.layout fun n r => do return (← Control.project p n r domains).rank.pids
    let parameters := (invocation.map fun i => parametersOf i.template i.values).getD #[]
    let extents := (invocation.map fun i => extentsOf i.template).getD #[]
    let kind := if invocation.isSome then "template" else "control"
    let images := fun _ => match invocation with
      | some i => [i.encode]
      | none => [p.code.encode]
    return { kind, program := p.program, blocks := p.code.blocks, parameters, extents, prediction, images }

/-- Reconstruct the logical part of a bulk launch for this predicted
    fiber. Zero-length shards do not perform work. -/
private def bulkPids (q : Prediction) (v : Slice) : List Nat :=
  let start := fun i => i * (v.total / q.nodes) + min i (v.total % q.nodes)
  q.pids.filter fun pid =>
    max v.first (start pid) < min v.stop (start (pid+1))

private def workerCall (op : Op) : Option (Nat × Nat) :=
  match op with
  | .spawn i k .. => some (i, k)
  | .memory (.launch i _ s _) | .memory (.stencil i _ _ s) => some (i, s.worker)
  | _ => none

/-- Match by textual block order, independently of the first-visit order
    used to assign site numbers. Discard inconsistent tables as a unit. -/
private def callNames (g : Graph) (notes : Toolchain.CallNotes) : Option (Std.HashMap Nat String) := do
  let mut names : Std.HashMap Nat String := {}
  let mut i := 0
  for b in g.blocks do
    for a in b.actions do
      let some op := a.op? | continue
      let worker := (workerCall op).map Prod.snd
      unless worker.isSome || (op matches .memory (.dispatch ..)) do continue
      let (name, line) ← notes[i]?
      guard ((Parser.name '@' name).isOk && line > 0 && line < 2^64)
      if let some id := worker then
        guard (names[id]?.getD name == name)
        names := names.insert id name
      i := i + 1
  guard (i == notes.size)
  return names

private def report (d : Toolchain.Document) (g : Graph) : Report := Id.run do
  let policy := d.policy.name
  let names := callNames g d.calls
  let containerVersion := if d.format == "source" then none else some ABI.image
  let locations := if names.isNone || d.calls.isEmpty then "unknown"
    else if d.format == "source" then "source" else "metadata"
  let mut r : Report := {
    format := d.format, containerVersion, locations, kind := g.kind, abi := d.abi, policy
    layout := g.program.layout, parameters := g.parameters, extents := g.extents
    parameter := if g.parameters.size == 1 then g.parameters[0]? else none
    prediction := g.prediction }
  -- LLVM.parts numbers distinct stencils in first-visit order.
  let mut stencils : Array Stencil := #[]
  for op in g.program.ops do
    if let .memory action := op then
      if let some s := action.rangeArgs? then
        if !stencils.contains s then stencils := stencils.push s
  let mut used : Std.HashSet Nat := {}
  let symbolic := if g.parameters.any (·.value.isNone) then
      g.extents.foldl (init := ({} : Std.HashSet Nat)) (fun s e => s.insert e.1)
    else {}
  let width := fun (v : Slice) =>
    if symbolic.contains v.region && v.stop == Control.Parameter.maximum then none else some v.count
  for b in g.blocks, block in [:g.blocks.size] do
    r := { r with blocks := r.blocks.push ⟨block, b.edges.map (·.dest)⟩ }
    let loan := fun site (v : Slice) access =>
      { block, site, region := v.region, access, first := v.first, count := width v : Loan }
    let mut primary := none
    for a in b.actions do
      let some op := a.op? | continue
      match op with
      | .memory (.alloc v) =>
        r := { r with regions := r.regions.push ⟨block, v.region, v.ty, width v, v.shared⟩ }
      | .memory (.launch i v ..) | .memory (.stencil i v ..) =>
        r := { r with loans := r.loans.push (loan i v "write") }
      | .memory (.startRead i v) =>
        r := { r with loans := r.loans.push (loan i v "read") }
      | .memory (.borrow i w) | .memory (.lend i w) =>
        if w.route == .kernel && w.right != .read && primary.isNone then primary := some w.view
        let access := match w.right with
          | .read => "read" | .write => "write" | .accumulate _ => "add"
        let mut l := { loan i w.view access with borrower := some w.user, route := some w.route }
        if let .readRange _ _ (.reg id) n _ := a then
          l := { l with offsetRegister := some id, windowCount := some n }
        r := { r with loans := r.loans.push l }
      | .memory (.dispatch first k _) =>
        let note := names.bind fun _ => d.calls[r.calls.size]?
        let signature : Signature := ⟨note.map Prod.fst, k.params, k.uniform⟩
        let pids := g.prediction.bind fun q => primary.map (bulkPids q)
        let call : Call := ⟨block, first, "kernel", none, note.map Prod.snd, #[s!"@slice{first}"],
          pids, some signature, some "relative", (k.params.map (toString ·.mode)) ++
            (Array.replicate k.uniform.size "scalar")⟩
        r := { r with calls := r.calls.push call }
        primary := none
      | _ => pure ()
      let some (site, k) := workerCall op | continue
      let mut functions := #[s!"@worker{k}"]
      let mut pids := none
      let mut operation := "launch"
      let mut sources := #[]
      match op with
      | .spawn _ _ _ target =>
        operation := "spawn"
        pids := g.prediction.map fun q => q.pids.filter target.includes
        if pids == some [] then functions := #[]
      | .memory (.launch _ v s value) =>
        sources := if !s.args.isEmpty then s.args.map argumentSource
          else if a matches .apply .. then #["uniform"]
          else if value.isSome then #["literal"] else #["index"]
        functions := functions.push (if s.args.isEmpty then s!"@range{k}" else s!"@stencil{stencils.idxOf s}")
        pids := g.prediction.map (bulkPids · v)
      | .memory (.stencil _ v _ s) =>
        if let some w := g.program.workers[k]? then sources := (s.inputs w).map argumentSource
        let i := stencils.idxOf s
        functions := functions.push s!"@stencil{i}"
        if g.program.workers[k]?.any (fun w => (s.inputs w).any Element.halo) then
          functions := functions.push s!"@edge{i}"
        pids := g.prediction.map (bulkPids · v)
      | _ => pure ()
      let line := names.bind fun _ => d.calls[r.calls.size]?.map Prod.snd
      used := used.insert k
      let origin := if operation == "launch" then some "absolute" else none
      let call : Call := ⟨block, site, operation, some k, line, functions, pids, none, origin, sources⟩
      r := { r with calls := r.calls.push call }
  for w in g.program.workers, k in [:g.program.workers.size] do
    if used.contains k then
      let name := names.bind (·[k]?)
      r := { r with workers := r.workers.push ⟨k, name, w.params, w.output⟩ }
  return r

/-- Never attach another program's dump on the strength of equal worker
    numbers. Check the complete binding and rank as well as the JIT policy.
    The observation describes compilation, not the path taken at runtime. -/
private def attach (r : Report) (g : Graph) (j : Json) : IO Report := do
  let some q := r.prediction | throw <| IO.userError "--jit-dump requires SIZE RANK"
  let checked : Except String Observation := do
    let log : Observation ← fromJson? j
    unless log.version == 1 do throw "unsupported JIT observation version"
    unless (log.size, log.rank) == (q.size, q.rank) do throw "different JIT world size or rank"
    unless log.policy == r.policy do throw "different JIT policy"
    unless (g.images ()).contains (← j.getObjVal? "image").compress do
      throw "different program image, boot binding or launch policy"
    RankTrace.checkDomains g.program.needsDomains q.size log.domains
    let mut expected : Std.HashSet String := {}
    let mut edges : Std.HashSet (String × String) := {}
    for c in r.calls do
      for name in c.functions do
        expected := expected.insert name
        if let some id := c.worker then
          if name != s!"@worker{id}" then edges := edges.insert (s!"@worker{id}", name)
    for f in log.functions do
      unless expected.contains f.name && f.before > 0 && f.after != some 0 &&
          f.inlinedInto.all (fun caller => edges.contains (f.name, caller)) do
        throw "inconsistent JIT function table"
      expected := expected.erase f.name
    unless expected.isEmpty do throw "missing JIT functions"
    return log
  let observation ← IO.ofExcept checked
  return { r with observation := some observation }

private def text (r : Report) : String := Id.run do
  let mut lines := #[s!"LLVOS {r.format}  {r.kind}  ABI {r.abi}  JIT {r.policy}"]
  lines := lines.push s!"  layout {(toJson r.layout).compress}  call locations {r.locations}"
  let endName := fun id => "%" ++ (r.extents.toList.lookup id).getD "?"
  if !r.parameters.isEmpty then
    let signature := String.intercalate ", " (r.parameters.toList.map fun p => s!"{p.type} %{p.name}")
    lines := lines.push s!"  @boot({signature})"
    for p in r.parameters do
      let value := (p.value.map fun n => match p.type with
        | "f32" => ScalarType.f32.format n.toUInt64
        | "f64" => ScalarType.f64.format n.toUInt64
        | _ => toString n).getD "unbound"
      lines := lines.push s!"    %{p.name}  {value}  minimum {p.minimum}"
  if let some q := r.prediction then
    lines := lines.push s!"  predicted rank {q.rank} of {q.size}  PIDs {q.pids}"
  for w in r.workers do
    let inputs := String.intercalate ", " (w.inputs.toList.map toString)
    lines := lines.push s!"  worker {w.id}  {w.name.getD "unknown"}({inputs}) -> {w.output}"
  for b in r.blocks do
    let dest := if b.successors.isEmpty then "return" else toString b.successors.toList
    lines := lines.push s!"  block {b.id} -> {dest}"
  for c in r.calls do
    let fn := if c.functions.isEmpty then "no local call" else String.intercalate ", " c.functions.toList
    let localPids := (c.pids.map (fun ids => s!"  PIDs {ids}")).getD ""
    let line := (c.line.map toString).getD "unknown"
    let callee := match c.kernel with
      | some k =>
        let params := k.params.toList.map fun (p : SliceParam) =>
          s!"{p.mode} {p.ty}" ++ p.shape?.elim "" fun (rows, cols) => s!" shape [{rows}, {cols}]"
        let all := params ++ k.uniform.toList.map toString
        s!"{k.name.getD "unknown"}({String.intercalate ", " all})"
      | none => s!"worker {c.worker.getD 0}"
    let origin := c.indexOrigin.elim "" fun base =>
      s!"  %index {base}  arguments [{String.intercalate ", " c.argumentSources.toList}]"
    lines := lines.push s!"  block {c.block}  site {c.site}  line {line}  {c.operation} {callee} -> {fn}{localPids}{origin}"
  for v in r.regions do
    let storage := if v.shared then "shared" else "distributed"
    lines := lines.push s!"  block {v.block}  region {v.id}  {storage} {v.element}[{(v.count.map toString).getD (endName v.id)}]"
  for l in r.loans do
    let stop := (l.count.map (fun n => toString (l.first + n))).getD (endName l.region)
    let extra := match l.offsetRegister, l.windowCount with
      | some i, some n => s!"  window from %v{i} count {n}"
      | _, _ => ""
    let user := match l.borrower with
      | some (.one pid) => s!"  on PID {pid}"
      | some .all => "  on all"
      | none => ""
    let route := (l.route.map (fun m => s!"  via {(toJson m).getStr?.toOption.getD "unknown"}")).getD ""
    lines := lines.push s!"  block {l.block}  site {l.site}  {l.access} region {l.region} [{l.first}, {stop}){extra}{user}{route}"
  if let some log := r.observation then
    lines := lines.push s!"  observed JIT rank {log.rank} of {log.size}  {log.policy}  LLVM instructions before -> after"
    unless log.domains.isEmpty do lines := lines.push s!"    shared-domain leaders {log.domains.toList}"
    for f in log.functions do
      let count := (f.after.map toString).getD "removed"
      let targets := if f.inlinedInto.isEmpty then "" else
        "  always-inline into " ++ String.intercalate ", " f.inlinedInto.toList
      let passes := if f.pipelineApplied then "  kernel pipeline" else ""
      lines := lines.push s!"    {f.name}  {f.before} -> {count}{targets}{passes}"
  return String.intercalate "\n" lines.toList

public def render (file : String) (args : Array String) (rank? : Option (Nat × Nat))
    (dump : Option String) (json : Bool) :
    IO String := do
  let bytes ← IO.FS.readBinFile file
  let d ← IO.ofExcept ((← Toolchain.readDocument bytes (notes := true)).mapError fun e => s!"{file}: {e}")
  let r ← match dump, rank? with
    | some dir, some (_, rank) => do
      let path := System.FilePath.mk dir / s!"rank-{rank}.jit.json"
      let content ← IO.FS.readFile path
      try
        let j ← IO.ofExcept (Json.parse content)
        let domains ← IO.ofExcept (j.getObjValAs? (Array Nat) "domains")
        let g ← graph d args rank? domains
        attach (report d g) g j
      catch e => throw <| IO.userError s!"{path}: {e}"
    | some _, none => throw <| IO.userError "--jit-dump requires SIZE RANK"
    | none, _ => do pure (report d (← graph d args rank? #[]))
  return if json then (toJson r).compress else text r

end LLVOS.Inspect
