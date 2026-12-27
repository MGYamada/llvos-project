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
    if let some (.inputRead ..) := ctx.env.lookup (Verify.inputKey src) then
      names := (Verify.inputKey src, Verify.inputKey p.dst) :: names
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
  for (src, _, b) in ctx.env.table.toList do
    if !alive b then continue
    let name := key src
    let origin := (src.dropPrefix "input ").toString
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
      let ty := ctx.typeOf old
      if let some target := expected then
        if ty != target.typeOf id then throw <| mismatch label name
      if ty.isFloat then result := { result with types := result.types.insert id ty }
    let v := relocate b id key
    if expected.isSome && prev != some v then throw <| mismatch label name
    result := result.set name v
  if let some target := expected then
    for (name, _) in target.env.table.toList do
      unless (result.env.lookup name).isSome do throw <| mismatch label name
    unless target.world == result.world do throw <| mismatch label "pending operations"
  let reversed := names.map Prod.swap
  let undo := fun name => (reversed.lookup name).getD name
  let target := expected.getD result
  unless Names.check ctx target key undo && Names.check target ctx undo key do
    throw <| mismatch label "owner or loan"
  return (result, ⟨dest, moves, drops⟩)

private def visit (source : Parser.Source) (steps : Array (Nat × Step)) (ctx : Context) :
    Except Diagnostic (Verify.State × Array Action) := do
  let mut state : Verify.State := { context := ctx }
  let mut actions := #[]
  -- Carry the cursor across iterations. Reading the old code array's size
  -- across Verify.step keeps it shared and copies every prefix on append.
  let mut emitted := 0
  for (n, step) in steps do
    match step with
    | .scalar a => actions := actions.push a
    | .read field pid =>
      let (id, _) ← (state.context.typedField field .i64).mapError (·.onLine n)
      actions := actions.push (.read id pid)
    | .resource l arg =>
      state ← Verify.step source state l
      if let ["wait", job] := l.words then
        if let some (.inputRead ..) := state.context.env.lookup (Verify.inputKey job) then
          state ← Verify.step source state ⟨n, ["stencil return", job]⟩
      for h : k in [emitted:state.code.size] do
        if let .print id := state.code[k] then actions := actions.push (.observe id)
        else if let some x := arg then actions := actions.push (.apply state.code[k] x)
        else actions := actions.push (.resource state.code[k])
      emitted := state.code.size
  return (state, actions)

private def locate (syn : Syntax) (code : Code) (msg : String) : Diagnostics := Id.run do
  let d := diagnostic .resourceState msg
  let some rest := (msg.splitOn "block ")[1]? | return d.single
  let some index := decimalNat? (rest.takeWhile Char.isDigit).toString | return d.single
  let some b := syn.locations[index]? | return d.single
  let mut line := b.term.number
  if msg.startsWith "rank-dependent worker input" then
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

/-- Preserve source locations without putting user strings, filenames
    or line numbers in the numeric program image. Only run on rejection. -/
private def invalidSSA (syn : Syntax) (msg : String) : Diagnostics := Id.run do
  let d := diagnostic .typeMismatch msg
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
      let scalar := match step with
        | .read .. => true
        | .scalar a => a.scalar
        | _ => false
      if !scalar then continue
      let (_, e) := b.body[k]!
      k := k+1
      unless SSA.legal true e && e.uses.all (fun x => SSA.available defs idx i k x.1 x.2) do
        return (d.onLine line).single
    unless b.exit.uses.all (fun x => SSA.available defs idx i (k+1) x.1 x.2) do
      return (d.onLine loc.term.number).single
  return d.single

def compile (s : Mixed.Source) : Except Diagnostics Checked := do
  let syn ← (parse s).mapError Diagnostic.single
  let idx ← (SSA.validate syn.graph true).mapError (invalidSSA syn)
  let mut entries := (Array.replicate syn.graph.size (none : Option Context)).set! 0 (some Verify.initial.context)
  let mut blocks : Array Block := Array.replicate syn.graph.size {}
  let mut next := 0
  for i in idx.order do
    let some ctx := entries[i]! | throw (diagnostic .resourceState "missing block state").single
    let (s', actions) ← (visit s.source syn.steps[i]! {ctx with next}).mapError Diagnostic.single
    next := s'.context.next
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
  let p ← code.check.mapError (locate syn code)
  Protocol.validate p.code |>.mapError (locate syn code)
  -- Explicit extracts retain their order even when a resource step
  -- emits several actions. Implicit reads of reduction results have no PID.
  let source : SourceMap := {
    choices := s.protocols.toArray.map fun l => ⟨l.number, l.words[1]!⟩
    blocks := syn.locations.map fun b => ⟨b.term.number, b.name⟩
    extracts := syn.steps.map fun steps => steps.filterMap fun
      | (line, .read field (some _)) => some ⟨line, field⟩
      | _ => none
  }
  return { p with source }

end LLVOS.Control.Source
