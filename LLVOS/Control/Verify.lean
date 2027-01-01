module

public import LLVOS.Control.Parse
public import LLVOS.Control.Names
public import LLVOS.Control.Protocol

public section

namespace LLVOS.Control.Source
open Verify (Context Binding)

private def slot : Binding → Option Nat
  | .field i .. | .pending i .. | .window i .. | .inputRead i .. | .returned i .. => some i
  | _ => none

private def alive : Binding → Bool
  | .consumed | .field _ _ .released => false
  | _ => true

private def matchesKind (kind : String) (b : Binding) : Bool :=
  match b with
  | .pending .. => kind == "ticket" || kind == "resource"
  | .field .. => kind == "field" || kind == "resource"
  | .view v => kind == "slice" || kind == "resource" ||
      (kind == "region" && v.first == 0 && v.total == v.count)
  | .window .. => kind == "window" || kind == "resource"
  | _ => false

private def aliases (ctx : Context) (pred : Nat) (transfers : Array Transfer) :
    Except Diagnostic (List (String × String)) := do
  let mut names := []
  for p in transfers do
    let some src := p.inputs.lookup pred |
      throw <| (diagnostic .invalidReference s!"no input for {p.dst}").onLine p.line
    let some b := ctx.env.lookup src |
      throw <| (diagnostic .invalidReference s!"missing linear input {src}" [src]).onLine p.line
    unless alive b && matchesKind p.kind b do
      throw <| (diagnostic .typeMismatch s!"expected a live {p.kind} at {src}" [src]).onLine p.line
    if (names.lookup src).isSome then
      throw <| (diagnostic .resourceState s!"duplicate linear phi input {src}" [src]).onLine p.line
    names := (src, p.dst) :: names
    for i in [:ctx.next] do
      let key := Verify.inputKey (Parser.inputName src i)
      unless ctx.env.lookup key matches some (.inputRead ..) do break
      names := (key, Verify.inputKey (Parser.inputName p.dst i)) :: names
  return names

private def relocate (b : Binding) (id : Nat) (renameKey : String → String) : Binding :=
  match b with
  | .field _ t a => .field id t a
  | .pending _ (.request src) a => .pending id (.request (renameKey src)) a
  | .pending _ token a => .pending id token a
  | .inputRead _ v job => .inputRead id v (renameKey job)
  | .window _ w => .window id w
  | b => b

private def mismatch (label name : String) : Diagnostic :=
  diagnostic .resourceState s!"linear resource or loan invariant differs for {name} at {label}" [name]
    (some "Return each loan on every path, or transfer matching rights with phi")

/-- The first predecessor fixes canonical slots. Other predecessors transfer
    names and both halves of any stencil simultaneously. Only the selected
    incoming bindings participate. View identity includes allocation and range. -/
private def transfer (syn : Syntax) (idx : SSA.Index) (pred dest : Nat)
    (ctx : Context) (expected : Option Context) : Except Diagnostic (Context × Edge) := do
  let names ← aliases ctx pred syn.transfers[dest]!
  let key := fun name => (names.lookup name).getD name
  let label := syn.locations[dest]!.name
  let mut result : Context := { world := ctx.world, next := (expected.map (·.next)).getD ctx.next }
  let mut moves := #[]
  let mut drops := #[]
  let mut swapped : List (String × String) := []
  for (src, _, b) in ctx.env.table.toList do
    if !alive b then continue
    let name := key src
    let origin := Verify.visibleJob (src.dropPrefix "input ").toString
    if (names.lookup src).isNone then
      let visible := syn.origins[origin]?.any fun i => i != dest && idx.dominates i dest
      if !visible then
        if let .field id _ .owned := b then
          drops := drops.push id
          continue
        throw <| mismatch label src
    if (result.env.lookup name).isSome then throw <| mismatch label name
    let prev := expected.bind fun c => c.env.lookup name
    let mut id := 0
    if let some old := slot b then
      id := (prev.bind slot).getD old
      if id != old then
        if (names.lookup src).isNone then throw <| mismatch label name
        moves := moves.push (old, id)
      if let .window _ w := b then
        let count := ctx.readCounts.getD old w.view.count
        if let some target := expected then
          unless target.readCounts.getD id w.view.count == count do throw <| mismatch label name
        result := { result with readCounts := result.readCounts.insert id count }
      let ty := ctx.typeOf old
      if let some target := expected then
        if ty != target.typeOf id then throw <| mismatch label name
      if ty.isFloat then result := { result with types := result.types.insert id ty }
    if let .view view := b then
      if let some (.view target) := prev then
        if view.region != target.region then
          unless syn.transfers[dest]!.any (fun p => p.kind == "region" && p.dst == name) &&
              view.first == 0 && view.count == view.total &&
              {view with region := target.region} == target do
            throw <| mismatch label name
          if ctx.env.table.toList.any (fun p => p.2.2.loan.any (·.view.region == view.region)) then
            throw <| diagnostic .resourceState s!"region {src} still has a loan at {label}" [src]
          -- The runtime swaps the handles. For the ownership proof match
          -- each physical allocation to its unchanged owner in the header.
          let some header := expected | throw <| mismatch label name
          let some (physical, _, _) := header.env.table.toList.find? (fun p => p.2.2 == b) |
            throw <| mismatch label name
          swapped := (src, physical) :: swapped
          moves := moves.push (view.region, target.region)
          result := result.set name (.view target)
          continue
    let v := relocate b id key
    if expected.isSome && prev != some v then throw <| mismatch label name
    result := result.set name v
  if let some target := expected then
    for (name, _) in target.env.table.toList do
      unless (result.env.lookup name).isSome do throw <| mismatch label name
    unless target.world == result.world do throw <| mismatch label "pending operations"
  let owners := swapped ++ names.filter (fun pair => (swapped.lookup pair.1).isNone)
  let ownerKey := fun name => (owners.lookup name).getD name
  let reversed := owners.map Prod.swap
  let undo := fun name => (reversed.lookup name).getD name
  let target := expected.getD result
  unless Names.check ctx target ownerKey undo && Names.check target ctx undo ownerKey do
    throw <| mismatch label "owner or loan"
  return (result, ⟨dest, moves, drops⟩)

private def launchKernel (s : Verify.State) (k : SliceKernel)
    (shape : Shape) (job fn : String) (args : SliceKernel.Arguments) :
    Except Diagnostic Verify.State := do
  unless k.params.size == args.params.size && k.uniform == args.scalars.map Prod.fst do
    throw <| diagnostic .typeMismatch s!"incorrect argument list for kernel {fn}" [fn]
  let mut c := s.context
  c.fresh job
  let first := c.next
  let mut code := s.code
  let mut count := none
  for p in k.params, actual in args.params, src in args.names, i in [:k.params.size] do
    unless actual == {p with shape? := none} do
      throw <| diagnostic .typeMismatch
        s!"{fn} argument {i+1} requires {p.mode} {p.ty}, got {actual.mode} {actual.ty}" [src]
    let v ← c.view src
    Parser.requireType p.ty v.ty src [src]
    if let some (rows, cols) := p.shape? then
      let suffix := shape.regions.contains v.region && v.stop == Parameter.maximum
      unless suffix || p.fits v.count do
        throw <| diagnostic .invalidRange
          s!"{fn} argument {i+1} has length {v.count}, expected shape [{rows}, {cols}]" [src]
    if p.mode != .read then
      if let some len := count then
        if len != v.count then throw <| diagnostic .invalidRange "kernel outputs must have equal lengths" [src]
      count := some v.count
    let right : Right := match p.mode with
      | .read => .read
      | .write | .inout => .write
      | .add => .accumulate (c.epoch v.region true)
    for j in [:i] do
      if let some (.window _ prev) := c.env.lookup (Verify.kernelKey j job) then
        unless (Loan.mk v right).compatible ⟨prev.view, prev.right⟩ do
          throw <| diagnostic .loanConflict
            s!"{fn} arguments {j+1} and {i+1} conflict on [{max v.first prev.view.first},{min v.stop prev.view.stop})"
            [args.names[j]!, src] (some "Pass disjoint slices for conflicting arguments of the same launch")
    c.available ⟨v, right⟩
    let w : Window := ⟨v, .all, right, .kernel⟩
    c ← c.event .start
    code := code.push (.memory (.lend c.next w))
    c := (c.withType v.ty).set (Verify.kernelKey i job) (.window c.next w)
    c := { c with next := c.next + 1 }
  let values := Array.replicate k.uniform.size 0
  return {s with context := c, code := code.push (.memory (.dispatch first k values))}

/-- A wait returns every named argument in declaration order. An earlier
    additive return retains its loan until the last contributor waits. -/
private def waitKernel (s : Verify.State) (job : String) : Except Diagnostic Verify.State := do
  let mut c := s.context
  let mut code := s.code
  for i in [:c.next] do
    let key := Verify.kernelKey i job
    let some (.window ..) := c.env.lookup key | break
    let (next, .memory (.close id commit)) ← c.close key |
      throw <| diagnostic .resourceState s!"invalid kernel loan for {job}"
    c := next
    code := code.push (.memory (.reclaim id commit))
  return {s with context := c, code}

/-- Select the representation before taking any loans. A split, merge or
    linear phi can change whether a given call covers a whole allocation. -/
private def sliceCall? (s : Mixed.Source) (ctx : Context) (shape : Shape)
    (l : Parser.Line) (fn : String) (rest : List String) :
    Except Diagnostic (Option (String × SliceKernel × SliceKernel.Arguments)) := do
  if let ")" :: rev := rest.reverse then
    let some k := s.kernels.lookup fn | throw <| diagnostic .unknownWorker s!"unknown slice kernel {fn}" [fn]
    return some (fn, k, ← SliceKernel.arguments rev.reverse)
  if let some alt := s.fallbacks[l.number]? then
    -- Unbound lengths all use Parameter.maximum during verification. Only
    -- identical constants or the same parameter guarantee matching extents.
    let mut extent := none
    for name in alt.args.names do
      let v ← ctx.view name
      let size := (v.total, shape.regions[v.region]?)
      if v.first != 0 || v.count != v.total || extent.any (· != size) then
        return some (alt.name, ← alt.kernel.get, alt.args)
      extent := some size
  return none

private def visit (regs : SSA.Text.Names) (s : Mixed.Source)
    (steps : Array (Nat × Step)) (ctx : Context) (initialShape : Shape) :
    Except Diagnostic (Verify.State × Array Action × Shape × Array SourceSite) := do
  let source := s.source
  let parameters := s.parameters
  let mut state : Verify.State := { context := ctx }
  let mut shape := initialShape
  let mut actions := #[]
  let mut kernels := #[]
  -- Carry the cursor across iterations. Reading the old code array's size
  -- across Verify.step keeps it shared and copies every prefix on append.
  let mut emitted := 0
  for (n, step) in steps do
    match step with
    | .scalar a => actions := actions.push a
    | .read field pid ty =>
      let (id, _) ← (state.context.typedField field ty).mapError (·.onLine n)
      actions := actions.push (.read id pid)
    | .resource l arg =>
      let mut l := l
      let mut uniforms := #[]
      if let [dst, "=", "alloc", ty, len, "across", "all"] := l.words then
        if len.startsWith "%" then
          let some idx := parameters.findIdx? (fun p => "%" ++ p.name == len) |
            throw <| (diagnostic .invalidReference s!"expected a declared @boot parameter for length {len}" [len]).onLine n
          unless parameters[idx]?.any (·.type == "i64") do
            throw <| (diagnostic .typeMismatch s!"allocation length {len} must be an i64 @boot parameter" [len]).onLine n
          shape := shape.allocate state.context.next idx
          l := { l with words := [dst, "=", "alloc", ty, toString Parameter.maximum, "across", "all"] }
      if let dst :: "=" :: "borrow.window" :: "read" :: src :: "from" :: offset :: "count" :: len :: rest := l.words then
        if offset.startsWith "%" then
          unless rest.head? == some "on" do
            throw <| SSA.Text.syntaxAt l "expected 'on PID' after window count"
          let some reg := arg | throw <| (diagnostic .invalidReference
            s!"expected a uniform i64 register for window offset {offset}" [offset]).onLine n
          let count ← l.check (Parser.number len (2^60-1))
          let v ← l.check (state.context.view src)
          unless 0 < count && count ≤ v.count do
            throw <| (diagnostic .invalidRange s!"window count {count} outside slice of length {v.count}" [src]).onLine n
          shape := shape.require v.region (v.first + count) n
          -- Reserve the entire slice until close, even across a back edge.
          state ← Verify.step source state {l with words := [dst, "=", "borrow.window", "read", src] ++ rest}
          let some (.memory (.borrow id w)) := state.code[emitted]? |
            throw <| SSA.Text.syntaxAt l "missing read window"
          let ctx := state.context
          state := { state with context := { ctx with readCounts := ctx.readCounts.insert id count } }
          actions := actions.push (.readRange id w reg count n)
          emitted := emitted + 1
          continue
      if let job :: "=" :: "launch" :: fn :: "(" :: rest := l.words then
        if let some (name, k, args) ← l.check (sliceCall? s state.context shape l fn rest) then
          state ← l.check (launchKernel state k shape job name args)
          if name != fn then kernels := kernels.push (SourceSite.mk n name)
          for (ty, x) in args.scalars do
            if x.startsWith "%" then uniforms := uniforms.push (SSA.Value.reg (← l.check (SSA.Text.lookup regs x)))
            else uniforms := uniforms.push (.lit (← l.check (Parser.typedLiteral ty x)))
        else
          if let some bulk := Parser.bulk? l.words then
            for input in bulk.inputs n do state ← Verify.step source state input
          state ← Verify.step source state l
      else if let ["wait", job] := l.words then
        if state.context.env.lookup (Verify.kernelKey 0 job) matches some (.window ..) then
          state ← l.check (waitKernel state job)
        else state ← Verify.step source state l
      else state ← Verify.step source state l
      if !parameters.isEmpty then
        -- Split/merge operations disappear from numeric code. A split
        -- must still yield two nonempty slices after binding.
        if let [_, ",", right, "=", "split", _, "at", _] := l.words then
          let v ← state.context.view right
          shape := shape.require v.region (v.first + 1) n
        if let _ :: "=" :: "borrow.window" :: _ :: _ :: "from" :: _ := l.words then
          if let some (.memory (.borrow _ w)) := state.code[emitted]? then
            shape := shape.require w.view.region w.view.stop n
      if let ["wait", job] := l.words then
        for i in [:state.context.next] do
          let key := Parser.inputName job i
          unless state.context.env.lookup (Verify.inputKey key) matches some (.inputRead ..) do break
          state ← Verify.step source state ⟨n, ["stencil return", key]⟩
      for h : k in [emitted:state.code.size] do
        if let .print id := state.code[k] then actions := actions.push (.observe id)
        else if state.code[k] matches .memory (.lend ..) | .memory (.startRead ..) then
          actions := actions.push (.resource state.code[k])
        else if let .memory (.dispatch id kernel _) := state.code[k] then
          if uniforms.isEmpty then actions := actions.push (.resource state.code[k])
          else actions := actions.push (.invoke id kernel uniforms)
        else if let some x := arg then actions := actions.push (.apply state.code[k] x)
        else actions := actions.push (.resource state.code[k])
      emitted := state.code.size
  return (state, actions, shape, kernels)

/-- On rejection, replay private-buffer transitions with their source
    positions. Either predecessor can be the one carrying a live buffer. -/
private def privateError? (syn : Syntax) (idx : SSA.Index) : Option Diagnostic := Id.run do
  let mut entries := (Array.replicate (syn.graph.size + 1) (none : Option Local.Owners)).set! 0 (some [])
  entries := entries.set! syn.graph.size (some [])
  let mut sites : Std.HashMap Nat SourceSite := {}
  for i in idx.order do
    let b := syn.locations[i]!
    let mut owners := entries[i]!.getD []
    for (line, step) in syn.steps[i]! do
      let .scalar (.scratch op) := step | continue
      if let .alloc id _ := op then
        if let some l := b.body.find? (·.number == line) then sites := sites.insert id ⟨line, l.words.headD ""⟩
      match Local.check owners op with
      | .ok next => owners := next
      | .error msg =>
        let name := (sites[op.slot]?.map (·.name)).getD b.name
        return some ((diagnostic .resourceState s!"{msg} ({name} in {b.name})" [name]).onLine line)
    let edges := syn.graph[i]!.exit.targets
    for j in (if edges.isEmpty then [syn.graph.size] else edges) do
      if let some other := entries[j]! then
        if other != owners then
          let diff := (owners ++ other).find? fun (id, _) => owners.lookup id != other.lookup id
          if let some site := diff.bind fun pair => sites[pair.1]? then
            return some ((diagnostic .resourceState s!"unreleased rank-private allocation {site.name} on a control path"
              [site.name] (some s!"Use 'release {site.name}' before leaving the arm that owns it")).onLine site.line)
      else entries := entries.set! j (some owners)
  return none

private def Step.definesRegister : Step → Bool
  | .read .. => true
  | .scalar a => a.scalar
  | _ => false

private def locate (syn : Syntax) (idx : SSA.Index) (code : Code) (msg : String) : Diagnostics := Id.run do
  let d := diagnostic .resourceState msg
  if msg.contains "private" || msg.contains "inconsistent resource invariant" then
    if let some detail := privateError? syn idx then return detail.single
  if msg.contains "reuses a consumed right" then
    if let .ok regions := Protocol.splits code (Protocol.decisionResults code) then
      let mut seen : Std.HashSet Nat := {}
      for r in regions.mergeSort (fun a b => a.root ≤ b.root) do
        let mut used := #[]
        for j in r.inside do
          for (n, step) in syn.steps[j]! do
            let .scalar a := step | continue
            let some id := Protocol.decision? a | continue
            if seen.contains id then return (d.onLine n).single
            used := used.push id
        for id in used do seen := seen.insert id
  let some rest := (msg.splitOn "block ")[1]? | return d.single
  let some index := decimalNat? (rest.takeWhile Char.isDigit).toString | return d.single
  let some b := syn.locations[index]? | return d.single
  let mut line := b.term.number
  -- The scalar graph cannot see operands of resource instructions.
  -- Replay their use positions only when the numeric checker rejects one.
  if msg.contains "type or dominance" then
    if let .ok defs := SSA.infer syn.graph 3 then
      let mut pos := 1
      for (n, step) in syn.steps[index]! do
        if let .resource l (some (.reg id)) := step then
          let words := (b.body.find? (·.number == n)).map (·.words) |>.getD l.words
          let offset := l.words.contains "borrow.window"
          let operand := words.findIdx (fun x => syn.registers[x]? == some id)
          let ty := if offset then ScalarType.i64 else
            (Parser.scalarType (words[operand-1]?.getD "")).toOption.getD .i64
          unless SSA.available defs idx index pos (.ofScalar ty) (.reg id) do
            let name := (words.find? fun x => syn.registers[x]? == some id).getD ""
            let role := if offset then "window offset" else "worker input"
            return ((diagnostic .typeMismatch
              s!"{role} {name} requires a dominating {ty} register (type or dominance)" [name]
              (some s!"Define {name} as {ty} before this instruction on every incoming path")).onLine n).single
        if step.definesRegister then pos := pos + 1
  if msg.startsWith "rank-dependent worker input" || msg.startsWith "rank-dependent window offset" then
    -- Only on rejection, recover the first marked argument from the same
    -- analysis as Protocol.splits. Earlier launches may be uniform.
    if let .ok (marked, _) := Protocol.rankDependence code (Protocol.decisionResults code) then
      for (n, step) in syn.steps[index]! do
        if let .resource _ (some arg) := step then
          if Protocol.bit marked arg then
            line := n
            break
  if msg.contains "private" || msg.contains "choice" || msg.contains "receive" then
    if let some site := b.body.find? fun l => l.words.any (fun w =>
        ["alloc.local", "local.load", "local.store", "decide", "receive"].contains w) then
      line := site.number
  return {d with reason := s!"{msg} ({b.name})", line := some line}.single

/-- Preserve source locations without putting user strings or filenames
    in the numeric program image. Dynamic bounds diagnostics also retain
    the borrow line at runtime. Only run this search on rejection. -/
private def invalidSSA (syn : Syntax) (source : Parser.Source) (msg : String) : Diagnostics := Id.run do
  let d := diagnostic .typeMismatch msg
  if SSA.connected syn.graph then
    if let .error i := SSA.traversal syn.graph then
      let name := syn.locations[i]!.name
      if let some label := source.boot.find? (·.words == [(name.drop 1).toString ++ ":"]) then
        return ((diagnostic .resourceState s!"{msg} ({name})" [name]).onLine label.number).single
  let .ok idx := SSA.index syn.graph | return d.single
  let .ok defs := SSA.infer syn.graph 3 | return d.single
  for b in syn.graph, i in [:syn.graph.size] do
    let loc := syn.locations[i]!
    let phiLines := loc.body.filter fun l => l.words[2]? == some "phi" &&
      !l.words[3]?.any linearKind
    for p in b.phis, line in phiLines do
      unless SSA.phiOK syn.graph idx defs i p do
        return {d with reason := s!"{msg} at {loc.name}", line := some line.number}.single
    let mut k := 0
    for (line, step) in syn.steps[i]! do
      if !step.definesRegister then continue
      let (_, e) := b.body[k]!
      k := k+1
      unless SSA.legal true e && e.uses.all (fun x => SSA.available defs idx i k x.1 x.2) do
        return (d.onLine line).single
    unless b.exit.uses.all (fun x => SSA.available defs idx i (k+1) x.1 x.2) do
      if let .branch (.reg id) .. := b.exit then
        if let some defn := defs[id]?.join then
          if defn.ty != .int 1 then
            let name := loc.term.words[2]!
            let (ty, compare) := match defn.ty with
              | .int _ => (toString defn.ty, "icmp ne")
              | .fp t => (toString t, "fcmp one")
            return ((diagnostic .typeMismatch s!"branch condition {name} has type {ty}, expected i1" [name]
              (some s!"Compare it first with '%cond = {compare} {ty} {name}, 0', then use 'br i1 %cond'")).onLine loc.term.number).single
      return (d.onLine loc.term.number).single
  return d.single

private def compileShape (s : Mixed.Source) : Except Diagnostics (Checked × Shape) := do
  let syn ← (parse s).mapError Diagnostic.single
  let idx ← (SSA.validate syn.graph true).mapError (invalidSSA syn s.source)
  let mut entries := (Array.replicate syn.graph.size (none : Option Context)).set! 0 (some Verify.initial.context)
  let mut blocks : Array Block := Array.replicate syn.graph.size {}
  let mut next := 0
  let mut shape := Shape.start s.parameters
  let mut kernelNames : Std.HashMap Nat String := {}
  for i in idx.order do
    let some ctx := entries[i]! | throw (diagnostic .resourceState "missing block state").single
    let (s', actions, updated, kernels) ← (visit syn.registers s syn.steps[i]! {ctx with next} shape).mapError fun d => Id.run do
      if let some l := syn.locations[i]!.body.find? (fun l => d.line == some l.number) then
        if let ["print", "i64", name] := l.words then
          if syn.registers.contains name && ctx.env.lookup name == none then
            return ((diagnostic .typeMismatch s!"{name} is a register, print requires a field" [name]
              (some s!"Use '%job = spawn @identity(i64 {name}) on 0' followed by 'wait %job'")).onLine l.number).single
      return d.single
    next := s'.context.next
    shape := updated
    for site in kernels do kernelNames := kernelNames.insert site.line site.name
    let targets := syn.graph[i]!.exit.targets.eraseDups
    if targets.isEmpty then s'.shutdown
    let mut edges := #[]
    for dest in targets do
      let prev := entries[dest]!
      let (ctx, edge) ← (transfer syn idx i dest s'.context prev).mapError fun d =>
        let loc := syn.locations[i]!
        let line := d.line.getD ((syn.transfers[dest]![0]?.map (·.line)).getD loc.term.number)
        {d with line := some line, reason := s!"{d.reason} (edge {loc.name} -> {syn.locations[dest]!.name})"}.single
      edges := edges.push edge
      if prev.isNone then entries := entries.set! dest (some ctx)
    blocks := blocks.set! i ⟨actions, edges⟩
  let code : Code := ⟨s.source.system, s.source.workers.map Prod.snd, syn.choices, syn.graph, blocks, none⟩
  let p ← (code.check s.parameters.isEmpty).mapError (locate syn idx code)
  Protocol.validate p.code s.parameters.size |>.mapError (locate syn idx code)
  -- Explicit extracts retain their order even when a resource step
  -- emits several actions. Implicit reads of reduction results have no PID.
  let source : SourceMap := {
    kernelNames
    choices := s.protocols.toArray.map fun l => ⟨l.number, l.words[1]!⟩
    blocks := syn.locations.map fun b => ⟨b.term.number, b.name⟩
    extracts := syn.steps.map fun steps => steps.filterMap fun
      | (line, .read field (some _) _) => some ⟨line, field⟩
      | _ => none
  }
  return ({ p with source }, shape)

/-- Preserve the fixed-graph API without exposing the intermediate shape
    of a parameterized source as an executable program. -/
def compile (s : Mixed.Source) : Except Diagnostics Checked := do
  if !s.parameters.isEmpty then throw (diagnostic .invalidArgument "expected a fixed @boot()").single
  return (← compileShape s).1

def compileTemplate (s : Mixed.Source) : Except Diagnostics (Template × SourceMap) := do
  let (p, shape) ← compileShape s
  return (Template.capture s.parameters shape p.code, p.source)

end LLVOS.Control.Source
