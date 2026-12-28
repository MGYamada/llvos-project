module

public import LLVOS.SSA.Attributes

public section

namespace LLVOS.SSA.Inline
open Parser (Line)

/-! Close the set of operations admitted to a distributed worker. Expand
    direct calls before constructing numeric SSA. No function pointers,
    LLVM bodies or unresolved symbols enter the saved worker graph. -/

structure Raw where
  header : List String
  body : List Line

structure Module where
  defs : Std.HashMap String Raw := {}
  attrs : Std.HashMap String (List String) := {}
  deriving Inhabited

private structure Function where
  arg : String
  input : ScalarType
  output : ScalarType
  fast : Bool
  blocks : Array Text.Block
  sourceSize : Nat
  limit? : Option ReturnLimit
  integerOnly? : Option String

/-- Remove only recognized, non-semantic attachments. llvm-dis prints
    metadata references as !N. Process the suffix from right to left. -/
private def stripMetadata : List String → Except Diagnostic (List String)
  | ref :: kind :: "," :: rest => do
    if kind.startsWith "!" && ref.startsWith "!" && (decimalNat? (ref.drop 1).toString).isSome then
      unless ["!dbg", "!llvm.loop", "!prof", "!unpredictable", "!annotation"].contains kind do
        throw <| diagnostic .invalidArgument s!"unsupported instruction metadata {kind}"
      stripMetadata rest
    else return (ref :: kind :: "," :: rest).reverse
  | ws => .ok ws.reverse

/-- Recover the argument spilled by Clang at -O0. The LLVM verifier has
    already checked SSA names and alignment syntax. Require the complete
    use list to consist of one initialization followed by plain loads.
    Neither the address nor a memory instruction enters numeric SSA. -/
private def promoteSlot (name arg : String) (b : Text.Block) : Except Diagnostic Text.Block := do
  let bad := fun reason => diagnostic .invalidArgument s!"cannot promote alloca in {name}: {reason}"
  let mut slot : Option (String × Nat) := none
  let mut stored := false
  let mut reads : Std.HashSet String := {}
  let mut body := #[]
  for l in b.body do
    match l.words with
    | [addr, "=", "alloca", "i64", ",", "align", a] =>
      if slot.isSome then throw <| bad "expected a single alloca"
      let some align := decimalNat? a | throw <| bad "invalid alloca alignment"
      slot := some (addr, align)
    | ["store", "i64", v, ",", "ptr", addr, ",", "align", a] =>
      let some (p, align) := slot | throw <| bad "store before alloca"
      unless !stored && addr == p && v == arg do
        throw <| bad "expected one store of the argument to the local slot"
      unless (decimalNat? a).any (· ≤ align) do throw <| bad "store exceeds alloca alignment"
      stored := true
    | [dst, "=", "load", "i64", ",", "ptr", addr, ",", "align", a] =>
      let some (p, align) := slot | throw <| bad "load before alloca"
      unless stored && addr == p do throw <| bad "load requires the initialized local slot"
      unless (decimalNat? a).any (· ≤ align) do throw <| bad "load exceeds alloca alignment"
      reads := reads.insert dst
    | ws =>
      if ws[2]? == some "alloca" then throw <| bad "expected alloca i64, align A"
      if ws[2]? == some "load" || ws.head? == some "store" then
        throw <| bad "only plain i64 load and store are supported"
      if slot.any (fun (p, _) => ws.contains p) then
        throw <| bad s!"unsupported use of the local address in {ws[2]?.getD (ws.headD "")}"
      body := body.push { l with words := ws.map (fun x => if reads.contains x then arg else x) }
  if slot.any (fun (p, _) => b.term.words.contains p) then throw <| bad "local address escapes"
  if reads.isEmpty then throw <| bad "expected a load after initialization"
  let term := { b.term with words := b.term.words.map (fun x => if reads.contains x then arg else x) }
  return { b with body, term }

private def prepare (m : Module) (name : String) : Except Diagnostic Function := do
  let some defn := m.defs[name]? |
    throw <| diagnostic .unknownWorker s!"cannot check call to {name} without a local definition" [name]
  let before := defn.header.takeWhile (· != name)
  let after := (defn.header.drop before.length).drop 1
  let output ← Text.signatureType (before.getLast?.getD "")
  let limit? ← returnLimit? name output before.dropLast
  let "(" :: ty :: args := after | throw <| diagnostic .typeMismatch "expected one worker argument"
  let input ← Text.signatureType ty
  let params := if args.head? == some "noundef" then args.drop 1 else args
  let arg :: rest := params | throw <| diagnostic .typeMismatch s!"missing worker parameter in {name}"
  unless arg.startsWith "%" do
    throw <| diagnostic .typeMismatch s!"unsupported parameter attribute {arg} in {name}"
  let ")" :: suffix := rest |
    throw <| diagnostic .typeMismatch s!"expected one worker parameter in {name}"
  let integerOnly? ← functionAttributes name (suffix.flatMap fun x => m.attrs[x]?.getD [x])
  let mut clean := #[]
  for l in defn.body do
    let ws ← stripMetadata l.words.reverse
    let ws ← match ws with
      | dst :: "=" :: rhs => do
        let call := if rhs.head? == some "tail" then rhs.drop 1 else rhs
        if let ["call", out, target, "(", ty, v, ")"] := call then
          if (out == "float" && target == "@llvm.sqrt.f32" ||
              out == "double" && target == "@llvm.sqrt.f64") && out == ty then
            pure [dst, "=", "sqrt", ty, v]
          else pure ws
        else pure ws
      | _ => pure ws
    clean := clean.push { l with words := ws }
  let bs ← Text.blocks clean.toList (if arg == "%0" then "%1" else "%0")
  let sourceSize := bs.foldl (fun n b => n + b.body.size + 1) 0
  let mut f : Function := ⟨arg, input, output, before.contains "fastcc", bs, sourceSize, limit?, integerOnly?⟩
  if bs.any (fun b => b.body.any (fun l => l.words[2]? == some "alloca")) then
    unless bs.size == 1 && input == .i64 && output == .i64 do
      throw <| diagnostic .invalidArgument s!"alloca in {name} requires a single-block i64 (i64) function"
    let some b := bs[0]? | throw <| diagnostic .invalidArgument s!"missing entry block in {name}"
    f := { f with blocks := #[← promoteSlot name arg b]
                  integerOnly? := integerOnly? <|> some s!"alloca in {name}" }
  return f

private structure Call where
  dst : String
  target : String
  value : String
  input : String
  output : String
  fast : Bool

private def call? (l : Line) : Option Call := do
  let dst :: "=" :: rhs := l.words | none
  let rhs := if rhs.head? == some "tail" then rhs.drop 1 else rhs
  let "call" :: xs := rhs | none
  let fast := xs.head? == some "fastcc"
  let xs := if fast then xs.drop 1 else xs
  let xs := if xs.head? == some "noundef" then xs.drop 1 else xs
  let output :: target :: "(" :: input :: ys := xs | none
  guard (["i64", "float", "double"].contains input && ["i64", "float", "double"].contains output)
  let ys := if ys.head? == some "noundef" then ys.drop 1 else ys
  let [value, ")"] := ys | none
  guard (target.startsWith "@")
  return ⟨dst, target, value, input, output, fast⟩

/-- Generated prefixes contain unquoted spaces and cannot be LLVM names.
    A continuation is the new predecessor for all outgoing edges of the
    original block, including a back edge to the same source block. -/
private def qualify (scope x : String) : String :=
  if scope.isEmpty || !x.startsWith "%" then x else "%in " ++ scope ++ " " ++ x

private def continuation (scope : String) (line : Nat) := s!"%after {scope} {line}"

private structure Expansion where
  remaining : Nat := 65536
  integerOnly? : Option String := none
  returns : Array (ReturnLimit × String) := #[]

private def expand (m : Module) (stack : List String) (scope : String) (f : Function)
    (state : Expansion) : Nat → Except Diagnostic (Array Text.Block × Expansion)
  | 0 => throw <| diagnostic .invalidArgument "worker call depth exceeds 64"
  | depth+1 => do
    let size := f.sourceSize
    if size > state.remaining then throw <| diagnostic .invalidArgument "expanded worker is too large"
    let mut state := { state with
      remaining := state.remaining - size
      integerOnly? := state.integerOnly? <|> f.integerOnly? }
    let rename := qualify scope
    let mut last : Std.HashMap String String := {}
    for b in f.blocks do
      for l in b.body do
        if (call? l).isSome then last := last.insert b.name (continuation scope l.number)
    let mut out := #[]
    for b in f.blocks do
      let mut label := rename b.name
      let mut body := #[]
      for l in b.body do
        let some c := call? l | do
          if l.words[2]? == some "call" || (l.words[2]? == some "tail" && l.words[3]? == some "call") then
            if let some callee := l.words.find? (·.startsWith "@") then
              throw <| diagnostic .typeMismatch s!"unsupported helper signature or call to {callee}" []
                (some s!"Use a local unary helper with i64, float or double types, e.g. 'call i64 {callee}(i64 %x)'")
          let phi := l.words[2]? == some "phi"
          let ws := l.words.map fun x => if phi then last[x]?.getD (rename x) else rename x
          body := body.push { l with words := ws }
          continue
        if stack.contains c.target then
          throw <| diagnostic .invalidArgument s!"recursive worker call to {c.target}"
        let child ← prepare m c.target
        unless c.input == child.input.llvm && c.output == child.output.llvm do
          throw <| diagnostic .typeMismatch s!"signature mismatch at {c.target}"
        unless c.fast == child.fast do
          throw <| diagnostic .invalidArgument s!"calling convention mismatch at {c.target}"
        let nested := s!"{scope}.{l.number}"
        let (blocks, next) ← expand m (c.target :: stack) nested child state depth
        state := next
        let some entry := blocks[0]? | throw <| Text.syntaxAt l "missing callee entry"
        let join := continuation scope l.number
        let copy := [qualify nested child.arg, "="] ++
          if child.input.isFloat then
            ["select", "i1", "true", ",", c.input, rename c.value, ",", c.input, rename c.value]
          else ["add", "i64", rename c.value, ",", "0"]
        body := body.push { l with words := copy }
        out := out.push (Text.Block.mk label body ⟨l.number, ["br", "label", entry.name]⟩)
        let mut incoming := #[]
        for block in blocks do
          if let ["ret", ty, v] := block.term.words then
            unless ty == c.output do throw <| Text.syntaxAt l s!"return type mismatch at {c.target}"
            incoming := incoming.push ["[", v, ",", block.name, "]"]
            out := out.push { block with term := ⟨l.number, ["br", "label", join]⟩ }
          else out := out.push block
        if incoming.isEmpty then throw <| Text.syntaxAt l s!"no returning path through {c.target}"
        let phi := [rename c.dst, "=", "phi", c.output] ++ List.intercalate [","] incoming.toList
        label := join
        body := #[{ l with words := phi }]
      let term := { b.term with words := b.term.words.map rename }
      if let some limit := f.limit? then
        if let ["ret", "i64", v] := term.words then
          state := { state with returns := state.returns.push (limit, v) }
      out := out.push ⟨label, body, term⟩
    return (out, state)

/-- Inlining is bounded independently of the fuel for reference execution.
    Recheck the entire expanded graph, including actual argument copies and
    all return edges, with the same verifier as a decoded image. -/
def worker (m : Module) (name : String) : Except Diagnostic Worker := do
  let f ← prepare m name
  let (blocks, state) ← expand m [name] "" f {} 64
  Text.worker f.arg f.input f.output blocks fun regs g => do
    if let some attr := state.integerOnly? then
      if f.input.isFloat || f.output.isFloat || g.usesFloat then
        throw <| diagnostic .invalidArgument s!"function attribute {attr} requires an integer-only worker"
    checkReturns state.returns regs g

end LLVOS.SSA.Inline
