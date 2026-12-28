module

public import LLVOS.SSA.Parse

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

private def prepare (m : Module) (name : String) : Except Diagnostic Function := do
  let some defn := m.defs[name]? |
    throw <| diagnostic .unknownWorker s!"cannot check call to {name} without a local definition" [name]
  let before := defn.header.takeWhile (· != name)
  let after := (defn.header.drop before.length).drop 1
  let output ← Text.signatureType (before.getLast?.getD "")
  let "(" :: ty :: args := after | throw <| diagnostic .typeMismatch "expected one worker argument"
  let input ← Text.signatureType ty
  let params := args.takeWhile (· != ")")
  let some arg := params.getLast? | throw <| diagnostic .typeMismatch "missing worker parameter"
  unless arg.startsWith "%" && (params.dropLast.all (· == "noundef")) do
    throw <| diagnostic .typeMismatch "expected one unqualified i64, float or double parameter"
  unless before.dropLast.all (fun w =>
      ["define", "internal", "private", "dso_local", "noundef", "hidden", "fastcc"].contains w) do
    throw <| diagnostic .invalidArgument s!"unsupported linkage or return attributes in {name}"
  let suffix := (args.drop params.length).drop 1
  for w in suffix.flatMap (fun x => m.attrs[x]?.getD [x]) do
    unless ["{", "}", "local_unnamed_addr", "unnamed_addr", "nounwind", "noinline", "alwaysinline",
        "inlinehint", "willreturn", "mustprogress", "norecurse", "nofree", "nosync", "speculatable",
        "optnone", "optsize", "minsize", "cold", "hot", "memory", "(", "none", ")",
        "uwtable", "sync", "async", "!dbg"].contains w || w.startsWith "!" do
      throw <| diagnostic .invalidArgument s!"unsupported function attribute {w} in {name}"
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
  return ⟨arg, input, output, before.contains "fastcc", bs⟩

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

private def expand (m : Module) (stack : List String) (scope : String) (f : Function)
    (budget : Nat) : Nat → Except Diagnostic (Array Text.Block × Nat)
  | 0 => throw <| diagnostic .invalidArgument "worker call depth exceeds 64"
  | depth+1 => do
    let size := f.blocks.foldl (fun n b => n + b.body.size + 1) 0
    if size > budget then throw <| diagnostic .invalidArgument "expanded worker is too large"
    let mut left := budget - size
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
        let (blocks, rest) ← expand m (c.target :: stack) nested child left depth
        left := rest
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
      out := out.push ⟨label, body, { b.term with words := b.term.words.map rename }⟩
    return (out, left)

/-- Inlining is bounded independently of the fuel for reference execution.
    Recheck the entire expanded graph, including actual argument copies and
    all return edges, with the same verifier as a decoded image. -/
def worker (m : Module) (name : String) : Except Diagnostic Worker := do
  let f ← prepare m name
  let (blocks, _) ← expand m [name] "" f 65536 64
  Text.worker f.arg f.input f.output blocks

end LLVOS.SSA.Inline
