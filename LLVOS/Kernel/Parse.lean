module

public import LLVOS.Kernel.Check
public import LLVOS.SSA.Parse
public import LLVOS.Reader

public section

namespace LLVOS.SliceKernel
open Parser (Line)
open SSA.Text (Names lookup numericToken)

def mode : String → Except Diagnostic SliceMode
  | "read" => pure .read
  | "write" => pure .write
  | "add" => pure .add
  | other => throw <| diagnostic .windowRight s!"expected read, write or add, got {other}"

structure Arguments where
  params : Array SliceParam := #[]
  names : Array String := #[]
  scalar : Option (ScalarType × String) := none

def arguments (ws : List String) : Except Diagnostic Arguments := do
  let mut args : Arguments := {}
  for words in ws.splitOn "," do
    if args.scalar.isSome then
      throw <| diagnostic .invalidArgument "a kernel accepts one optional scalar after its slice arguments"
    match words with
    | [access, t, name] =>
      Parser.name '%' name
      let p := SliceParam.mk (← mode access) (← Parser.scalarType t)
      args := {args with params := args.params.push p, names := args.names.push name}
    | [t, value] => args := {args with scalar := some (← Parser.scalarType t, value)}
    | _ => throw <| diagnostic .syntaxError "expected a slice argument such as 'read f64 %input'"
  return args

private def slot (args : Arguments) (access : SliceMode) (ty name : String) :
    Except Diagnostic Nat := do
  let some i := args.names.findFinIdx? (· == name) |
    throw <| diagnostic .invalidReference s!"unknown kernel slice {name}" [name]
  let some p := args.params[i.val]? | throw <| diagnostic .invalidReference "invalid kernel parameter"
  unless p.mode == access do
    throw <| diagnostic .windowRight s!"{name} has {p.mode} access, operation requires {access}" [name]
  Parser.requireType p.ty (← Parser.scalarType ty) name [name]
  return i.val

private def expression (args : Arguments) (regs : Names) (words : List String) :
    Except Diagnostic (SSA.Expr × Option KernelEffect) := do
  match words with
  | ["load", t, name, ",", index] =>
    let i ← slot args .read t name
    let ty ← Parser.scalarType t
    let x ← SSA.Text.value regs 64 index
    return (if ty.isFloat then .fpExternal ty else .external 64, some (.load i x))
  | [op, "i64", x, ",", y] =>
    if op == "udiv" || op == "urem" then
      let a ← SSA.Text.value regs 64 x
      let b ← SSA.Text.value regs 64 y
      return (.external 64, some (if op == "udiv" then .udiv a b else .urem a b))
    return (← SSA.Text.expr regs words, none)
  | _ => return (← SSA.Text.expr regs (words.map numericToken), none)

private def definition (head : Line) (body : List Line) : Except Diagnostic (String × SliceKernel) := do
  let "define" :: "kernel" :: name :: "(" :: rest := head.words |
    throw <| SSA.Text.syntaxAt head "expected 'define kernel @name(...) {'"
  let "{" :: ")" :: rev := rest.reverse | throw <| SSA.Text.syntaxAt head "expected ') {'"
  head.check (Parser.name '@' name)
  let args ← head.check (arguments rev.reverse)
  let bs ← SSA.Text.blocks body
  let labels ← SSA.Text.labels bs
  let mut regs ← head.check (SSA.Text.defineName {} labels "%index")
  let mut reserved := labels
  for arg in args.names do
    head.check (Parser.parameterName arg)
    reserved ← head.check (SSA.Text.defineName reserved regs arg)
    regs ← head.check (SSA.Text.defineName regs reserved (arg ++ ".len"))
  if let some (_, scalar) := args.scalar then
    head.check (Parser.parameterName scalar)
    regs ← head.check (SSA.Text.defineName regs reserved scalar)
  for b in bs do
    for l in b.body do
      if let dst :: "=" :: _ := l.words then
        regs ← l.check (SSA.Text.defineName regs reserved dst)
  let mut graph := #[]
  let mut effects := #[]
  let mut results := #[]
  for b in bs do
    let mut phis := #[]
    let mut code := #[]
    let mut stores : Std.HashMap Nat SSA.Value := {}
    for l in b.body do
      if let [op, t, value, "to", dest] := l.words then
        let right ← match op with
          | "store" => pure SliceMode.write
          | "accumulate" => pure SliceMode.add
          | _ => throw <| SSA.Text.syntaxAt l "expected store or accumulate"
        let i ← l.check (slot args right t dest)
        if stores.contains i then throw <| SSA.Text.syntaxAt l s!"duplicate kernel output {dest}"
        let x ← if value.startsWith "%" then pure (SSA.Value.reg (← l.check (lookup regs value)))
          else pure (SSA.Value.lit (← l.check (Parser.typedLiteral (← Parser.scalarType t) value)))
        stores := stores.insert i x
        continue
      unless stores.isEmpty do throw <| SSA.Text.syntaxAt l "kernel stores must be followed by ret void"
      let dst :: "=" :: rhs := l.words |
        throw <| SSA.Text.syntaxAt l "expected a scalar computation, load, store or accumulate"
      if let "phi" :: t :: xs := rhs then
        unless code.isEmpty do throw <| SSA.Text.syntaxAt l "phi must precede the first instruction"
        phis := phis.push (← l.check (SSA.Text.phi regs labels dst (numericToken t) xs))
      else
        let (e, effect) ← l.check (expression args regs rhs)
        let id ← lookup regs dst
        code := code.push (id, e)
        if let some op := effect then effects := effects.push (id, op)
    let term ← b.term.check (SSA.Text.terminator regs labels b.term.words)
    let mut returned := #[]
    if term == .ret none then
      for p in args.params, i in [:args.params.size] do
        if p.mode == .read then continue
        let some v := stores[i]? | throw <| SSA.Text.syntaxAt b.term s!"missing kernel output {args.names[i]!}"
        returned := returned.push v
    else unless stores.isEmpty do throw <| SSA.Text.syntaxAt b.term "kernel stores require ret void"
    results := results.push returned
    graph := graph.push (SSA.Block.mk phis code term)
  let k : SliceKernel := ⟨args.params, args.scalar.map Prod.fst, graph, effects, results⟩
  head.check (k.check.mapError (diagnostic .typeMismatch ·))
  return (name, k)

/-- Preserve original line numbers and pass all remaining definitions to
    the ordinary mixed LLVM/LLO reader. Never interpret inline LLVM text
    as a callable slice operation. -/
def extract (text : String) : Except Diagnostic (String × List (String × SliceKernel)) := do
  if !text.contains "kernel" then return (text, [])
  let mut head : Option Line := none
  let mut inside := false
  let mut body := #[]
  let mut defs := []
  let mut lines := (text.splitOn "\n").toArray
  for l in Parser.tokenize (Reader.visible text) do
    if let some start := head then
      if l.words.head? == some "define" then throw <| SSA.Text.syntaxAt start "unterminated slice kernel"
      if l.words == ["}"] then
        let pair ← definition start body.toList
        if (defs.lookup pair.1).isSome then throw <| SSA.Text.syntaxAt start s!"duplicate kernel {pair.1}"
        defs := pair :: defs
        for i in [start.number-1:l.number] do lines := lines.set! i ""
        head := none
      else body := body.push l
    else if l.words.take 2 == ["define", "kernel"] then
      if inside then throw <| SSA.Text.syntaxAt l "kernel declarations must be top level"
      head := some l
      body := #[]
    else if l.words.head? == some "define" then inside := l.words.getLast? != some "}"
    else if l.words == ["}"] then inside := false
  if let some l := head then throw <| SSA.Text.syntaxAt l "unterminated slice kernel"
  return (String.intercalate "\n" lines.toList, defs.reverse)

end LLVOS.SliceKernel
