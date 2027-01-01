module

public import LLVOS.Control.Budget
public import LLVOS.Specialize

public section

namespace LLVOS.Control
open Lean

/-- All operations occur in first-visit order for site allocation, never
    as an unconditional schedule. Launch checks every possible block. -/
structure Projection where
  rank : LLVOS.Protocol.Projection
  commands : Array Storage.Command
  peak : Nat
  regions : List Protocol.Region

private structure Usage where
  rank : Nat := 0
  hosts : Array Nat
  peak : Nat := 0

private def adjust (u : Usage) (cmd : Storage.Command) (r : Nat) (limit : Option Nat) (add : Bool) :
    Except String Usage := do
  let update := fun x y : Nat => if add then x + y else x - y
  let rank := update u.rank (cmd.reserve r)
  let mut hosts := u.hosts
  if let some cap := limit then
    hosts := hosts.zipWith update (cmd.hostBytes ())
    for amount in hosts, leader in [:hosts.size] do
      if amount > cap then throw s!"host led by rank {leader} needs {amount} arena bytes, limit is {cap}"
  return ⟨rank, hosts, max rank u.peak⟩

/-- Restart each block from its checked set of live allocations. This also
    accounts for loop-carried storage, without summing exclusive branches. -/
def project (p : Checked) (n rank : Nat) (domains : Array Nat := #[]) : Except String Projection := do
  let rs ← Protocol.bind p n
  let prog := p.program
  let owner ← prog.checkLaunch n
  unless domains.isEmpty do RankTrace.checkDomains prog.needsDomains n domains
  if hr : rank < n then
    let plan ← LLVOS.Protocol.resolve p.analysis.types prog.ops.toList n (by omega) owner prog.policy prog.layout
    let mut commands := #[]
    let mut allocations : List (Nat × Storage.Command) := []
    let hasLocal := p.code.blocks.any (fun b => b.actions.any (· matches .scratch ..))
    let initial : Usage := { hosts := Array.replicate (max 1 domains.size) 0 }
    let mut peak := 0
    for i in p.analysis.cfg.order do
      let mut usage := initial
      for (id, slot) in p.analysis.entries[i]!.slots do
        if slot matches .region .. then
          let some cmd := allocations.lookup id | throw "missing loop-carried allocation"
          usage ← adjust usage cmd rank prog.policy.hostLimit true
      for a in p.code.blocks[i]!.actions do
        let some (.memory op) := a.op? | continue
        let cmd ← Storage.command plan.transport op domains
        commands := commands.push cmd
        match op with
        | .alloc v =>
          allocations := (v.region, cmd) :: allocations
          usage ← adjust usage cmd rank prog.policy.hostLimit true
        | .free id =>
          let some old := allocations.lookup id | throw "missing allocation at release"
          usage ← adjust usage old rank prog.policy.hostLimit false
        | _ => pure ()
      peak := max peak usage.peak
    if hasLocal then peak ← Budget.check p rs.regions n rank domains allocations
    return ⟨plan.project ⟨rank, hr⟩, commands, peak, rs.regions⟩
  throw s!"rank {rank} outside MPI world of size {n}"

def inspect (p : Checked) (n rank : Nat) (windows : Bool) : Except String String := do
  let q ← project p n rank
  let c := p.code
  let data := if windows then
      ("commands", toJson (q.commands.map (fun x => x.args rank)))
    else ("projection", toJson q.rank)
  let facts := Protocol.constants c.scalar rank n (c.layout.size n)
  let successors := c.scalar.map (fun b => Protocol.selected facts b.exit)
  let procedures := q.regions.map fun region =>
    let turns := (Protocol.projection c region rank).map fun (id, owner) =>
      let d := c.choices[id]!
      Json.mkObj [("choice", toJson id), ("role", toJson (if owner then "decide" else "receive")),
        ("owner", toJson d.owner), ("receivers", toJson (d.targets n))]
    Json.mkObj [("root", toJson region.root), ("join", toJson region.join), ("turns", toJson turns)]
  return (Json.mkObj [("rank", toJson rank), ("size", toJson n), ("nodes", toJson (c.layout.size n)),
    ("peakArenaBytes", toJson q.peak), ("choices", toJson c.choices), ("regions", toJson q.regions),
    ("procedures", toJson procedures), ("successors", toJson successors),
    ("order", toJson p.analysis.cfg.order), ("blocks", toJson c.blocks), ("control", toJson c.scalar), data]).pretty 100

private def table (name : String) (xs : Array Nat) : String :=
  let words := String.intercalate ", " (xs.toList.map fun v => s!"i64 {v}")
  s!"@{name} = private constant [{xs.size} x i64] [{words}]\n"

private def callback (op id : Nat) (value : String := "0") (ptr := "null") (count := 0)
    (dst := "") : String :=
  let result := if dst.isEmpty then "" else s!"%{dst} = "
  s!"  {result}call i64 %control(ptr %ctx, i64 {op}, i64 {id}, i64 {value}, ptr {ptr}, i64 {count})\n"

private def edgeName (i j : Nat) := s!"e{i}_{j}"

private def lower (p : Checked) {n : Nat} (r : Fin n) (q : Projection) : String := Id.run do
  let c := p.code
  let mut controls := [ABI.control.block]
  let add := fun (op : Nat) (xs : List Nat) => if xs.contains op then xs else op :: xs
  for block in c.blocks do
    controls := add (if block.edges.isEmpty then ABI.control.finish else ABI.control.edge) controls
    for action in block.actions do
      let opcode ← match action with
        | .scratch (.alloc ..) => pure ABI.control.alloc
        | .scratch (.store ..) => pure ABI.control.store
        | .scratch (.load ..) => pure ABI.control.load
        | .scratch (.free ..) => pure ABI.control.free
        | .apply .. => pure ABI.control.argument
        | .invoke _ _ xs => if xs.isEmpty then continue else pure ABI.control.argument
        | .observe .. => pure ABI.control.print
        | .readRange .. => pure ABI.control.readRange
        | .read .. => pure ABI.control.read
        | .decide .. => pure ABI.control.decide
        | .receive .. => pure ABI.control.receive
        | .calc | .resource .. => continue
      controls := add opcode controls
  let parts := LLVM.parts p.program r q.rank q.commands controls
  let mut globals := parts.globals
  for ty in [ScalarType.f32, .f64] do
    if !LLVM.usesSqrt p.program ty && c.scalar.usesSqrt ty then
      globals := globals ++ s!"declare {ty.llvm} @llvm.sqrt.{ty}({ty.llvm})\n"
  for d in c.choices, i in [:c.choices.size] do
    globals := globals ++ table s!"choice{i}" (d.members n)
  let mut body := "define internal void @llvos_execute" ++ LLVM.params ++ " {\n"
  let mut call := 0
  let outline := parts.calls.size > LLVM.chunkSize && !LLVM.hasDispatch p.program
  for i in p.analysis.cfg.order do
    let b := c.blocks[i]!
    let scalar := c.scalar[i]!
    body := body ++ s!"bb{i}:\n"
    if i == 0 then
      body := body ++ s!"  %v0 = add i64 0, {r.val}\n  %v1 = add i64 0, {n}\n" ++
        s!"  %v2 = add i64 0, {c.layout.size n}\n"
    for phi in scalar.phis do
      -- A switch may have several edges to one destination. Those edges
      -- share a transfer block, so only one input remains per predecessor.
      let unique := { phi with inputs := phi.inputs.toList.eraseDups.toArray }
      body := body ++ unique.llvm (fun j => edgeName j i)
    body := body ++ callback ABI.control.block i (toString p.analysis.types.size)
    let mut k := 0
    let mut pos := 0
    while pos < b.actions.size do
      let a := b.actions[pos]!
      if outline && (a matches .resource ..) then
        -- Outline only straight runs. All phi inputs, branches and
        -- observations stay in the original SSA function. A helper can
        -- therefore be entered on every iteration without a spill frame.
        let start := call
        while pos < b.actions.size && call - start < LLVM.chunkSize &&
            (b.actions[pos]! matches .resource ..) do
          pos := pos + 1
          call := call + 1
        let name := s!"@part{start}{LLVM.params}"
        let segment := String.join (parts.calls.extract start call).toList
        globals := globals ++ "define internal void " ++ name ++ " noinline {\n" ++
          segment ++ "  ret void\n}\n"
        body := body ++ "  call void " ++ name ++ "\n"
        continue
      pos := pos + 1
      if let .scratch op := a then
        match op with
        | .alloc id count => body := body ++ callback ABI.control.alloc id (toString count)
        | .store id off value => body := body ++ callback ABI.control.store id value.llvm (count := off)
        | .load id off =>
          let (reg, _) := scalar.body[k]!
          k := k + 1
          body := body ++ callback ABI.control.load id (count := off) (dst := s!"v{reg}")
        | .free id => body := body ++ callback ABI.control.free id
        continue
      if let .readRange id w offset count line := a then
        let threshold := if w.route == .auto && p.program.policy.windows.messages then
            Window.shortMessageBytes / 8 else 0
        globals := globals ++ table s!"read{id}" #[w.view.first, w.view.count, count, line, threshold]
        body := body ++ callback ABI.control.readRange id offset.llvm s!"@read{id}" 5 s!"status{id}" ++
          s!"  %ok{id} = icmp eq i64 %status{id}, 0\n" ++
          s!"  br i1 %ok{id}, label %read{id}, label %stop{id}\nstop{id}:\n  ret void\nread{id}:\n"
      if let .invoke id kernel args := a then
        for ty in kernel.uniform, arg in args, j in [:args.size] do
          let (ir, bits) := SSA.pack s!"input{call}_{j}" ty arg
          body := body ++ ir ++ callback ABI.control.argument id bits
      if let .apply op arg := a then
        let ty := (argumentType? c.workers p.analysis.types op).get!
        let (ir, bits) := SSA.pack s!"input{call}" ty arg
        body := body ++ ir ++ callback ABI.control.argument (argumentSite? op).get! bits
      if a.op?.isSome then
        body := body ++ parts.calls[call]!
        call := call + 1
        continue
      if let .observe site := a then
        body := body ++ callback ABI.control.print site (toString (q.rank.ty site).code)
        continue
      let (reg, e) := scalar.body[k]!
      k := k + 1
      match a with
      | .calc =>
        body := body ++ e.emit reg
      | .read site pid =>
        let ty := q.rank.ty site
        let dst := if ty.isFloat then s!"arg{reg}" else s!"v{reg}"
        body := body ++ callback ABI.control.read site (toString (pid.getD (2^64-1))) (dst := dst) ++ SSA.unpack reg ty
      | .decide d _ | .receive d =>
        let mut value := "0"
        if let .decide _ x := a then
          body := body ++ s!"  %send{reg} = zext i1 {x.llvm} to i64\n"
          value := s!"%send{reg}"
        let opcode := if a matches .decide .. then ABI.control.decide else ABI.control.receive
        body := body ++ callback opcode d value s!"@choice{d}" (c.choices[d]!.members n).size s!"r{reg}"
        body := body ++ s!"  %v{reg} = trunc i64 %r{reg} to i1\n"
      | _ => unreachable!
    if b.edges.isEmpty then body := body ++ callback ABI.control.finish i
    body := body ++ scalar.exit.llvm (edgeName i)
    for e in b.edges do
      let label := edgeName i e.dest
      let data := #[e.drops.size] ++ e.drops ++ e.moves.flatMap fun (src, dst) => #[src, dst]
      body := body ++ label ++ ":\n"
      if data.size == 1 then body := body ++ callback ABI.control.edge i (toString e.dest)
      else
        globals := globals ++ table label data
        body := body ++ callback ABI.control.edge i (toString e.dest) ("@" ++ label) data.size
      body := body ++ s!"  br label %bb{e.dest}\n"
  return globals ++ body ++ "}\n"

def emit (p : Checked) (n rank : Nat) (domains : Array Nat := #[])
    (budget : Option Nat := none) : Except String String := do
  let q ← project p n rank domains
  if let some limit := budget then
    if q.peak > limit then throw s!"rank {rank} needs {q.peak} arena bytes, limit is {limit}"
  if h : rank < n then return lower p ⟨rank, h⟩ q
  throw s!"invalid rank {rank}"

end LLVOS.Control
