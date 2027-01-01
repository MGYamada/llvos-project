module

public import LLVOS.Kernel.Check
public import LLVOS.SSA.Inline
public import LLVOS.Reader

public section

namespace LLVOS.SliceKernel
open Parser (Line)
open SSA.Text (Names lookup numericToken)

def mode : String → Except Diagnostic SliceMode
  | "read" => pure .read
  | "write" => pure .write
  | "inout" => pure .inout
  | "add" => pure .add
  | other => throw <| diagnostic .windowRight s!"expected read, write, inout or add, got {other}"

structure Arguments where
  params : Array SliceParam := #[]
  names : Array String := #[]
  scalars : Array (ScalarType × String) := #[]

private def groups (ws : List String) : Array (List String) := Id.run do
  let mut result := #[]
  let mut current := #[]
  let mut bracket := false
  for w in SSA.Text.brackets ws do
    if w == "," && !bracket then
      result := result.push current.toList
      current := #[]
    else
      if w == "[" then bracket := true
      if w == "]" then bracket := false
      current := current.push w
  return result.push current.toList

def arguments (ws : List String) (declaration := false) : Except Diagnostic Arguments := do
  let mut args : Arguments := {}
  for words in groups ws do
    match words with
    | access :: t :: name :: suffix =>
      unless args.scalars.isEmpty do throw <| diagnostic .invalidArgument "declare slices before scalar parameters"
      Parser.name '%' name
      let shape ← match suffix with
        | [] => pure none
        | ["shape", "[", r, ",", c, "]"] => do
          unless declaration do throw <| diagnostic .syntaxError "declare the shape on the kernel parameter"
          pure (some (← Parser.number r (2^60-1), ← Parser.number c (2^60-1)))
        | _ => throw <| diagnostic .syntaxError "expected shape [rows, columns]"
      let p := SliceParam.mk (← mode access) (← Parser.scalarType t) shape
      args := {args with params := args.params.push p, names := args.names.push name}
    | [t, value] => args := {args with scalars := args.scalars.push (← Parser.scalarType t, value)}
    | _ => throw <| diagnostic .syntaxError "expected a slice argument such as 'read double %input'"
  return args

private def slot (args : Arguments) (access : SliceMode) (ty name : String) :
    Except Diagnostic Nat := do
  let some i := args.names.findFinIdx? (· == name) |
    throw <| diagnostic .invalidReference s!"unknown kernel slice {name}" [name]
  let some p := args.params[i.val]? | throw <| diagnostic .invalidReference "invalid kernel parameter"
  unless p.mode == access || (p.mode == .inout && access != .add) do
    throw <| diagnostic .windowRight s!"{name} has {p.mode} access, operation requires {access}" [name]
  Parser.requireType p.ty (← Parser.scalarType ty) name [name]
  return i.val

private def expression (args : Arguments) (regs : Names) (words : List String) :
    Except Diagnostic (SSA.Expr × Option KernelEffect) := do
  match words with
  | ["load.offset", t, name, ",", delta] =>
    let i ← slot args .read t name
    unless ["-1", "1"].contains delta do
      throw <| diagnostic .invalidArgument "load.offset requires -1 or 1"
    let ty ← Parser.scalarType t
    return (if ty.isFloat then .fpExternal ty else .external 64, some (.offset i (delta == "1")))
  | ["load", t, name, ",", "[", row, ",", col, "]"] =>
    let i ← slot args .read t name
    let ty ← Parser.scalarType t
    let x ← SSA.Text.value regs 64 row
    let y ← SSA.Text.value regs 64 col
    return (if ty.isFloat then .fpExternal ty else .external 64, some (.load2D i x y))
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

private def definition (m : SSA.Inline.Module) (head : Line) (body : List Line) : Except Diagnostic (String × SliceKernel) := do
  let "define" :: "kernel" :: name :: "(" :: rest := head.words |
    throw <| SSA.Text.syntaxAt head "expected 'define kernel @name(...) {'"
  let "{" :: ")" :: rev := rest.reverse | throw <| SSA.Text.syntaxAt head "expected ') {'"
  head.check (Parser.name '@' name)
  let args ← head.check (arguments rev.reverse true)
  let raw ← SSA.Text.blocks body
  let bs ← SSA.Inline.kernelBlocks m name (raw.map fun b =>
    { b with body := b.body.map fun l => if l.words[2]? == some "call" then
        { l with words := l.words.map numericToken } else l })
  let labels ← SSA.Text.labels bs
  let mut regs ← head.check (SSA.Text.defineName {} labels "%index")
  let mut reserved := labels
  for arg in args.names do
    head.check (Parser.parameterName arg)
    reserved ← head.check (SSA.Text.defineName reserved regs arg)
    regs ← head.check (SSA.Text.defineName regs reserved (arg ++ ".len"))
  for arg in args.names do
    regs ← head.check (SSA.Text.defineName regs reserved (arg ++ ".base"))
  for (_, scalar) in args.scalars do
    head.check (Parser.parameterName scalar)
    regs ← head.check (SSA.Text.defineName regs reserved scalar)
  -- Materialize relative coordinates as ordinary SSA definitions at entry.
  let mut coords : Array (Nat × SSA.Expr) := #[]
  for p in args.params, arg in args.names do
    if p.mode == .read then continue
    if let some (_, cols) := p.shape? then
      for (suffix, op) in [(".row", SSA.Binary.udiv), (".col", SSA.Binary.urem)] do
        let dst := arg ++ suffix
        regs ← head.check (SSA.Text.defineName regs reserved dst)
        coords := coords.push (← lookup regs dst, .binary op 64 (.reg 0) (.lit cols.toUInt64))
  for b in bs do
    for l in b.body do
      if let dst :: "=" :: _ := l.words then
        regs ← l.check (SSA.Text.defineName regs reserved dst)
  let mut graph := #[]
  let mut effects := #[]
  let mut results := #[]
  for b in bs do
    let mut phis := #[]
    let mut code := if graph.isEmpty then coords else #[]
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
        l.check (SSA.Text.checkShift dst rhs)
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
  let k : SliceKernel := ⟨args.params, args.scalars.map Prod.fst, graph, effects, results⟩
  head.check (k.check.mapError (diagnostic .typeMismatch ·))
  return (name, k)

/-- A pointwise call can run directly through the range callback. Keep
    input and output names symbolic until actual loans have been checked. -/
private structure RangeCall where
  args : Arguments
  fn : String
  operands : List (List String)
  dest : String

/-- A stencil needs whole allocations. Retain the original call and share
    its checked kernel across all sites that need slice-relative indexing. -/
structure Fallback where
  name : String
  args : Arguments
  kernel : Thunk (Except Diagnostic SliceKernel)

abbrev Fallbacks := Std.HashMap Nat Fallback

private def rangeCall? (head : Line) (body : List Line) : Option (String × RangeCall) := do
  let "define" :: "kernel" :: name :: "(" :: rest := head.words | none
  let body := if body.head?.any (·.words == ["entry:"]) then body.drop 1 else body
  let "{" :: ")" :: rev := rest.reverse | none
  let args ← (arguments rev.reverse true).toOption
  guard (args.params.all (·.shape?.isNone))
  let [(dst, out)] := (args.names.zip args.params).toList.filter (·.2.mode != .read) | none
  guard (out.mode == .write || out.mode == .inout)
  let params := args.names.toList ++ (args.scalars.map Prod.snd).toList
  guard (params.Nodup && params.all (Parser.parameterName · |>.isOk) && (Parser.name '@' name).isOk)
  let ret :: store :: call :: before := body.reverse | none
  let result :: "=" :: "call" :: ty :: fn :: "(" :: words := call.words | none
  guard (!fn.startsWith "@llvm.")
  guard (ret.words == ["ret", "void"] && ty == toString out.ty &&
    store.words == ["store", ty, result, "to", dst])
  let ")" :: actual := words.reverse | none
  let mut env : Std.HashMap String (List String) := {}
  guard (args.scalars.size ≤ 1)
  for (t, x) in args.scalars do env := env.insert x [toString t, x]
  let mut live := []
  for l in before.reverse do
    let x :: "=" :: rhs := l.words | none
    guard (!params.contains x && !env.contains x && (Parser.parameterName x).isOk)
    let value ← match rhs with
      | ["add", "i64", base, ",", "%index"] => do
        guard (base == dst ++ ".base")
        pure ["i64", "%index"]
      | ["uitofp", "i64", i, "to", t] => do
        guard (env[i]? == some ["i64", "%index"] && ["f32","f64"].contains t)
        pure [t, "%index"]
      | [op, t, src, ",", index] => do
        if op == "add" || op == "fadd" then
          let [ta, "left", source] ← env[src]? | none
          guard (env[index]? == some [t, "right", source] && ta == t &&
            op == (if t == "i64" then "add" else "fadd"))
          pure [t, "neighbors", source]
        else
          let i ← args.names.findIdx? (· == src)
          let p ← args.params[i]?
          guard (t == toString p.ty && p.mode != .write)
          if op == "load" && index == "%index" then
            pure (if src == dst then [t, src] else [t, "element", src])
          else
            guard (op == "load.offset" && p.mode == .read && ["-1", "1"].contains index)
            pure [t, if index == "-1" then "left" else "right", src]
      | _ => none
    env := env.insert x value
    live := (x, rhs) :: live
  let mut used := actual
  for (x, rhs) in live do
    guard (used.contains x)
    used := rhs ++ used
  guard (params.all (fun x => x == dst || used.contains x))
  guard (!params.contains result && !env.contains result && (Parser.parameterName result).isOk)
  let operands ← (actual.reverse.splitOn ",").mapM fun ws => do
    let [t, x] := ws | none
    if !x.startsWith "%" then
      let scalar ← (Parser.scalarType t).toOption
      guard ((Parser.typedLiteral scalar x).isOk)
      return [t, x]
    let v ← env[x]?
    guard (v.head? == some t)
    return v
  return (name, ⟨args, fn, operands, dst⟩)

private def actuals (l : Line) (words : List String) (count : Nat) : Except Diagnostic (List String) := do
  let xs ← (words.splitOn ",").mapM fun group => do
    let [x] := group | throw <| SSA.Text.syntaxAt l "pass only values to launch, declare types and modes on the kernel"
    pure x
  unless xs.length == count do throw <| SSA.Text.syntaxAt l "incorrect argument list for kernel"
  return xs

private def lowerCall (l : Line) (job : String) (k : RangeCall) (ws : List String) :
    Except Diagnostic (List String × Arguments) := do
  let params := k.args.names.toList ++ (k.args.scalars.map Prod.snd).toList
  let xs ← actuals l ws params.length
  for x in xs.drop k.args.names.size do
    if x == "%index" || (xs.take k.args.names.size).contains x then
      throw <| (diagnostic .typeMismatch s!"expected uniform scalar argument, got {x}" [x]).onLine l.number
  let bindings := params.zip xs
  let resolve := fun x => (bindings.lookup x).getD x
  let dst := resolve k.dest
  for name in k.args.names do
    l.check (Parser.name '%' (resolve name))
    if name != k.dest && resolve name == dst then
      throw <| (diagnostic .loanConflict s!"conflicting read and write loans on {dst}" [dst]).onLine l.number
  let operands := k.operands.map fun a => a.map resolve
  let args := { k.args with names := k.args.names.map resolve
                            scalars := k.args.scalars.map fun (t, x) => (t, resolve x) }
  return ([job, "=", "launch", k.fn, "("] ++ (operands.intersperse [","]).flatten ++ [")", "write", dst], args)

/-- The built-in workers do not have source definitions for the inliner.
    Use their i64 operations only when no local definition overrides them. -/
private def fallbackKernel (m : SSA.Inline.Module) (head : Line) (body : List Line) :
    Except Diagnostic SliceKernel := do
  let body := body.map fun l => Id.run do
    let [dst, "=", "call", "i64", fn, "(", "i64", x, ")"] := l.words | return l
    if m.defs.contains fn then return l
    match fn with
    | "@identity" | "@fill" => return {l with words := [dst, "=", "add", "i64", x, ",", "0"]}
    | "@square" => return {l with words := [dst, "=", "mul", "i64", x, ",", x]}
    | _ => return l
  return (← definition m head body).2

/-- Preserve original line numbers and pass all remaining definitions to
    the ordinary mixed LLVM/LLO reader. Never interpret inline LLVM text
    as a callable slice operation. -/
def extract (text : String) : Except Diagnostic (String × List (String × SliceKernel) × Fallbacks) := do
  let tokens := Parser.tokenize (Reader.visible text)
  let mut m : SSA.Inline.Module := {}
  let mut pureHead : Option SSA.Inline.Header := none
  let mut pureBody := #[]
  for l in tokens do
    if let some h := pureHead then
      if l.words == ["}"] then
        m := { m with defs := m.defs.insert h.name ⟨h, pureBody.toList⟩ }
        pureHead := none
      else pureBody := pureBody.push l
    else if let some h := SSA.Inline.Header.parse? l.words then
      if (SSA.Text.signatureType h.result).isOk && l.words.getLast? == some "{" then
        pureHead := some h
        pureBody := #[]
    else if let "attributes" :: id :: "=" :: attrs := l.words then
      m := { m with attrs := m.attrs.insert id attrs }
  let mut head : Option Line := none
  let mut inside := false
  let mut body := #[]
  let mut defs : List (String × SliceKernel) := []
  let mut ranges : List (String × RangeCall × Thunk (Except Diagnostic SliceKernel)) := []
  let mut fallbacks : Fallbacks := {}
  let mut lines := (text.splitOn "\n").toArray
  for l in tokens do
    if let some start := head then
      if l.words.head? == some "define" then throw <| SSA.Text.syntaxAt start "unterminated slice kernel"
      if l.words == ["}"] then
        let name := start.words[2]?.getD ""
        if name == "@boot" || m.defs.contains name || (defs.lookup name).isSome || (ranges.lookup name).isSome then
          throw <| SSA.Text.syntaxAt start s!"duplicate kernel {name}"
        if let some pair := rangeCall? start body.toList then
          let call := pair.2
          let result := (call.args.params.find? (·.mode != .read)).map (·.ty.llvm)
          let declared := match m.defs[call.fn]? with
            | some raw => some raw.header.result
            | none => if ["@identity", "@fill", "@square"].contains call.fn then some "i64" else none
          if declared.isSome && result != declared then
            throw <| (diagnostic .typeMismatch s!"kernel result type differs from {call.fn}").onLine start.number
          let raw := body.toList
          ranges := (name, call, Thunk.mk fun _ => fallbackKernel m start raw) :: ranges
        else defs := (← definition m start body.toList) :: defs
        for i in [start.number-1:l.number] do lines := lines.set! i ""
        head := none
      else body := body.push {l with words := l.words.map Parser.lloToken}
    else if l.words.take 2 == ["define", "kernel"] then
      if inside then throw <| SSA.Text.syntaxAt l "kernel declarations must be top level"
      head := some {l with words := l.words.map Parser.lloToken}
      body := #[]
    else if l.words.head? == some "define" then inside := l.words.getLast? != some "}"
    else if l.words == ["}"] then inside := false
  if let some l := head then throw <| SSA.Text.syntaxAt l "unterminated slice kernel"
  for l in tokens do
    let job :: "=" :: "launch" :: fn :: "(" :: rest := l.words | continue
    let ")" :: rev := rest.reverse | throw <| SSA.Text.syntaxAt l "invalid kernel launch"
    let words ← if let some (call, kernel) := ranges.lookup fn then do
      let (words, args) ← lowerCall l job call rev.reverse
      if args.params.any (·.mode == .read) then
        fallbacks := fallbacks.insert l.number ⟨fn, args, kernel⟩
      pure words
    else do
      let some k := defs.lookup fn | throw <| (diagnostic .unknownWorker s!"unknown kernel {fn}" [fn]).onLine l.number
      let xs ← actuals l rev.reverse (k.params.size + k.uniform.toList.length)
      let args := (k.params.toList.zip xs).map fun (p, x) => [toString p.mode, toString p.ty, x]
      let args := args ++ (k.uniform.toList.zip (xs.drop k.params.size)).map fun (t, x) => [toString t, x]
      pure ([job, "=", "launch", fn, "("] ++ (args.intersperse [","]).flatten ++ [")"])
    lines := lines.set! (l.number - 1) (String.intercalate " " words)
  return (String.intercalate "\n" lines.toList, defs.reverse, fallbacks)

end LLVOS.SliceKernel
