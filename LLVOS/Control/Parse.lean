module

public import LLVOS.Control.Check
public import LLVOS.Control.Template
public import LLVOS.Mixed

public section

namespace LLVOS.Control.Source
open Parser (Line)
open SSA.Text (Names)

deriving instance Inhabited for Parser.Line
deriving instance Inhabited for SSA.Text.Block

structure Transfer where
  dst : String
  kind : String
  inputs : List (Nat × String)
  line : Nat

inductive Step where
  | scalar (a : Action)
  | read (field : String) (pid : Option Nat)
  | resource (l : Line) (arg : Option SSA.Value := none)

structure Syntax where
  graph : SSA.Graph
  steps : Array (Array (Nat × Step))
  transfers : Array (Array Transfer)
  locations : Array SSA.Text.Block
  origins : Names
  registers : Names
  choices : Array Choice

private def ranks : List String → Except Diagnostic (List Nat)
  | [rank] => do return [← Parser.number rank 2147483646]
  | rank :: "," :: rest => do return (← Parser.number rank 2147483646) :: (← ranks rest)
  | _ => .error <| diagnostic .syntaxError "expected a comma-separated list of ranks"

private def declaration (l : Line) : Except Diagnostic (String × Choice) := l.check do
  let "protocol" :: name :: "=" :: "choice" :: "i1" :: "from" :: rank :: "to" :: args := l.words |
    throw <| diagnostic .syntaxError "expected 'protocol %name = choice i1 from RANK to [RANK, ...]' or 'to all'"
  Parser.name '%' name
  let owner ← Parser.number rank 2147483646
  let mut receivers := none
  if args != ["all"] then
    let text := String.intercalate " " args
    unless text.startsWith "[" && text.endsWith "]" do
      throw <| diagnostic .syntaxError "expected [RANK, ...] or all"
    let ws := (((text.drop 1).dropEnd 1).toString.splitOn " ").filter (· != "")
    receivers := some (← ranks ws).toArray
  let c := Choice.mk owner receivers
  c.check.mapError (diagnostic .invalidTarget ·)
  return (name, c)

def linearKind (t : String) : Bool :=
  ["ticket", "field", "region", "slice", "window", "resource"].contains (t.dropPrefix "llo.").toString

private def result (ws : List String) : List (String × Bool) :=
  match ws with
  | a :: "," :: b :: "=" :: "split" :: _ => [(a, false), (b, false)]
  | ["broadcast root", dst, _] => [(dst, true)]
  | dst :: "=" :: "phi" :: ty :: _ => [(dst, !linearKind ty)]
  | dst :: "=" :: op :: _ =>
    [(dst, SSA.Text.scalar op || ["decide", "receive", "extract", "local.load"].contains op)]
  | _ => []

private def expression (regs choices : Names) (rhs : List String) : Except Diagnostic (SSA.Expr × Step) := do
  match rhs with
  | ["extract", "i64", field, "on", pid] =>
    return (.external 64, .read field (some (← Parser.number pid 2147483646)))
  | ["receive", "i1", c] =>
    return (.external 1, .scalar (.receive (← SSA.Text.lookup choices c)))
  | ["decide", "i1", x, ",", c] =>
    return (.external 1, .scalar (.decide (← SSA.Text.lookup choices c) (← SSA.Text.value regs 1 x)))
  | _ => return (← SSA.Text.expr regs rhs, .scalar .calc)

private def operation (l : Line) (regs : Names) : Step :=
  match l.words with
  | _ :: "=" :: "borrow.window" :: "read" :: _ :: "from" :: start :: "count" :: _ :: _ =>
    .resource l (regs[start]?.map SSA.Value.reg)
  | [dst, "=", mode, fn, "(", "i64", arg, ")", kind, place] =>
    if let some reg := regs[arg]? then
      -- Built-in spawn arguments such as %rank retain their per-PID semantics.
      if mode == "launch" || (mode == "spawn" && 3 ≤ reg) then
        let words := [dst, "=", mode, fn, "(", "i64", "0", ")", kind, place]
        .resource {l with words} (some (.reg reg))
      else .resource l
    else .resource l
  | _ => .resource l

private def body (b : SSA.Text.Block) (regs labels choices buffers : Names) (preds : List Nat) :
    Except Diagnostic (SSA.Block × Array (Nat × Step) × Array Transfer) := do
  let mut steps := #[]
  let mut phis := #[]
  let mut transfers := #[]
  let mut code := #[]
  for l in b.body do
    match l.words with
    | [dst, "=", "alloc.local", "i64", count] =>
      let n ← l.check (Parser.number count (2^60-1))
      let id ← l.check (SSA.Text.lookup buffers dst)
      steps := steps.push (l.number, .scalar (.scratch (.alloc id n)))
    | ["local.store", "i64", value, "to", name, ",", offset] =>
      let k ← l.check (Parser.number offset (2^60-1))
      let id ← l.check (SSA.Text.lookup buffers name)
      let v ← l.check (SSA.Text.value regs 64 value)
      steps := steps.push (l.number, .scalar (.scratch (.store id k v)))
    | [dst, "=", "local.load", "i64", name, ",", offset] =>
      let k ← l.check (Parser.number offset (2^60-1))
      let id ← l.check (SSA.Text.lookup buffers name)
      code := code.push (← SSA.Text.lookup regs dst, SSA.Expr.external 64)
      steps := steps.push (l.number, .scalar (.scratch (.load id k)))
    | ["release", name] =>
      if let some id := buffers[name]? then
        steps := steps.push (l.number, .scalar (.scratch (.free id)))
      else steps := steps.push (l.number, .resource l)
    | dst :: "=" :: "phi" :: ty :: args =>
      unless steps.isEmpty do throw <| SSA.Text.syntaxAt l "phi must precede the first instruction"
      if linearKind ty then
        let inputs ← l.check <| SSA.Text.incoming labels args
        unless !inputs.isEmpty && (inputs.map Prod.fst).mergeSort == preds.mergeSort &&
            inputs.all (fun (p, v) => inputs.lookup p == some v) do
          throw <| SSA.Text.syntaxAt l s!"phi for {dst} does not cover the predecessor edges"
        transfers := transfers.push (Transfer.mk dst (ty.dropPrefix "llo.").toString inputs l.number)
      else phis := phis.push (← l.check (SSA.Text.phi regs labels dst ty args))
    | ["broadcast root", dst, _] =>
      steps := steps.push (l.number, Step.resource l)
      if regs.contains dst then
        code := code.push (← SSA.Text.lookup regs dst, SSA.Expr.external 64)
        steps := steps.push (l.number, .read dst none)
    | dst :: "=" :: rhs =>
      if regs.contains dst then
        let (e, step) ← l.check <| expression regs choices rhs
        code := code.push (← SSA.Text.lookup regs dst, e)
        steps := steps.push (l.number, step)
      else if let some bulk := Parser.bulk? l.words then
        let uniform := (bulk.args.toList.filterMap fun a =>
          if a.kind == .element && regs.contains a.value then some a.value else none).eraseDups
        if uniform.length > 1 then
          throw <| SSA.Text.syntaxAt l "a bulk launch accepts one uniform i64 register"
        let arg := uniform.head?.bind fun x => regs[x]?.map SSA.Value.reg
        let words := l.words.map fun s => if uniform.contains s then "uniform register" else s
        let some b := Parser.bulk? words | throw <| SSA.Text.syntaxAt l "invalid bulk launch"
        for input in b.inputs l.number do
          steps := steps.push (l.number, .resource input)
        steps := steps.push (l.number, .resource {l with words} arg)
      else steps := steps.push (l.number, operation l regs)
    | _ => steps := steps.push (l.number, .resource l)
  let term ← b.term.check (SSA.Text.terminator regs labels b.term.words)
  return (⟨phis, code, term⟩, steps, transfers)

/-- Assign immutable SSA registers in signature order. Template.capture
    removes the placeholders before storing the unbound graph. ABI 10
    keeps its original restriction on direct uses in resource operations. -/
private def parameterize (bs : Array SSA.Text.Block) (params : Array Parameter) :
    Except Diagnostic (Array SSA.Text.Block) := do
  let legacy := Parameter.legacy params
  for p in params do
    let name := "%" ++ p.name
    for b in bs do
      if b.name == name then
        throw <| (diagnostic .duplicateName s!"block label conflicts with @boot parameter {name}" [name]).onLine b.term.number
      for l in b.body do
        if !l.words.contains name then continue
        if (result l.words).any (·.1 == name) then
          throw <| (diagnostic .duplicateName s!"cannot redefine read-only @boot parameter {name}" [name]).onLine l.number
        match l.words with
        | [_, "=", "alloc", _, n, "across", "all"] => if n == name then continue
        | _ :: "=" :: op :: _ =>
          if SSA.Text.scalar op || op == "phi" then continue
          if !legacy && ["spawn", "launch", "borrow.window", "decide"].contains op then continue
        | "local.store" :: _ => if !legacy then continue
        | _ => pure ()
        throw <| (diagnostic .invalidArgument s!"unsupported use of @boot parameter {name}" [name]
          (some s!"Use '{name}' in integer control arithmetic or an i64 parameter for an allocation length")).onLine l.number
  return bs.modify 0 fun b =>
    let init := params.map fun p =>
      Line.mk b.term.number ["%" ++ p.name, "=", "add", p.type, "0", ",", "0"]
    { b with body := init ++ b.body }

def parse (s : Mixed.Source) : Except Diagnostic Syntax := do
  let bs ← parameterize (← SSA.Text.blocks s.source.boot) s.parameters

  let labels ← SSA.Text.labels bs
  for b in bs do
    if ["%rank", "%size", "%nodes", "%pid", "%index"].contains b.name then
      throw <| SSA.Text.syntaxAt b.term s!"reserved block label {b.name}"
  let mut regs : Names := [("%rank", 0), ("%size", 1), ("%nodes", 2)].foldl
    (fun m kv => Std.HashMap.insert m kv.1 kv.2) {}
  let mut origins : Names := {}
  let mut decisions : Names := {}
  let mut buffers : Names := {}
  let mut roots : Std.HashMap String String := {}
  let mut choices := #[]
  for line in s.protocols do
    let (name, choice) ← declaration line
    if decisions.contains name || regs.contains name || labels.contains name then
      throw <| SSA.Text.syntaxAt line s!"duplicate protocol name {name}"
    decisions := decisions.insert name choices.size
    choices := choices.push choice
  for b in bs, i in [:bs.size] do
    let mut integerReduction := false
    for l in b.body do
      if let [dst, "=", "reduce.add", "i64", field] := l.words then
        roots := roots.insert dst field
      if let _ :: "=" :: "fcmp" :: _ := l.words then
        throw <| (diagnostic .unknownInstruction "unsupported operation fcmp in @boot" []
          (some "Compare floating values in a worker returning i64")).onLine l.number
      for (dst, scalar) in result l.words do
        if origins.contains dst || regs.contains dst || labels.contains dst || decisions.contains dst ||
            ["%pid", "%index"].contains dst then
          throw <| (diagnostic .duplicateName s!"duplicate or reserved name {dst}" [dst]).onLine l.number
        origins := origins.insert dst i
        if l.words[2]? == some "alloc.local" then
          l.check (Parser.name '%' dst)
          buffers := buffers.insert dst buffers.size
        if scalar && (l.words.head? != some "broadcast root" || integerReduction) then
          regs ← l.check (SSA.Text.defineName regs labels dst)
      integerReduction := l.words[2]?.any (["reduce.add", "window.sum"].contains ·) &&
        l.words[3]? == some "i64"
  let explain := fun d : Diagnostic => Id.run do
    if d.code matches .invalidReference then
      if let some name := d.names.head? then
        if let some src := roots[name]? then
          return { d with
            reason := s!"{name} is a field on PID 0"
            suggestion := some s!"Use '{name} = reduce.add i64 {src} on all' or 'extract i64 {name} on 0' on its owner" }
    return d
  let mut preds : Array (List Nat) := Array.replicate bs.size []
  for b in bs, i in [:bs.size] do
    let term ← b.term.check (SSA.Text.terminator regs labels b.term.words)
    for j in term.targets do preds := preds.modify j (i :: ·)
  let mut graph := #[]
  let mut steps := #[]
  let mut transfers := #[]
  for b in bs, i in [:bs.size] do
    let (block, actions, moves) ← (body b regs labels decisions buffers preds[i]!).mapError explain
    graph := graph.push block
    steps := steps.push actions
    transfers := transfers.push moves
  return ⟨graph, steps, transfers, bs, origins, regs, choices⟩

end LLVOS.Control.Source
