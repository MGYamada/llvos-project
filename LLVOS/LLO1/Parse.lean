module

public import LLVOS.LLO1.Program

public section

namespace LLVOS.LLO1
open SSA.Text (Names lookup value tyOf)
open SSA (Ty Value)
open ABI (Access)
open Parser (Line)

def failAt (n : Nat) (msg : String) : Diagnostic :=
  (diagnostic .syntaxError msg).onLine n

private def symbol (name : String) : Except Diagnostic Unit := do
  Parser.name '@' name
  if name.startsWith "@llvos." || name.startsWith "@llvos_" ||
      name.startsWith "@__llvos" || name.startsWith "@llvm." then
    throw <| diagnostic .invalidIdentifier s!"reserved symbol {name}"

-- LLVM prints a display-only comment before the is.fpclass mask. Remove
-- it from verified library text before the tokens become part of an Image.
private def libraryWords (ws : List String) : List String := Id.run do
  let _ :: "=" :: "call" :: "i1" :: fn :: _ := ws | return ws
  unless fn.startsWith "@llvm.is.fpclass." do return ws
  let [before, comment] := ws.splitOn "/*" | return ws
  let [_, after] := comment.splitOn "*/" | return ws
  return before ++ after

/-- The library path only receives LLVM-verified, disassembled IR. Reject
    unsupported module constructs instead of erasing their semantics. -/
private def definitions (lines : List Line) (library : Bool) :
    Except Diagnostic (Array (Definition × Locations)) := do
  let mut out := #[]
  let mut head : Option Line := none
  let mut body := #[]
  let mut locs := #[]
  for line in lines do
    if !library && line.words.any (·.startsWith "@llo.private.") then
      throw <| failAt line.number "reserved private LLVM library name"
    if let some h := head then
      if line.words == ["}"] then
        out := out.push (⟨h.words, body⟩, ⟨h.number, locs⟩)
        head := none
        body := #[]
        locs := #[]
      else
        body := body.push (if library then libraryWords line.words else line.words)
        locs := locs.push line.number
    else
      if library && line.words.head? == some "source_filename" then continue
      unless line.words.head? == some "define" && line.words.getLast? == some "{" do
        throw <| failAt line.number "expected a function definition with an opening brace"
      if library && ["kernel", "llo"].contains (line.words[1]?.getD "") then
        throw <| failAt line.number "expected an ordinary calculation function"
      -- All scalar definitions in a source module are private to its
      -- Image. LLVM-only visibility does not affect the scalar call ABI.
      let header := match line.words with
        | "define" :: linkage :: t :: args =>
          if ["internal", "private", "external"].contains linkage && !["llo", "kernel"].contains t then
            "define" :: t :: args
          else line.words
        | _ => line.words
      head := some {line with words := header}
  if let some h := head then throw <| failAt h.number "unterminated function"
  return out

def parse (text : String) (libraries : Array String := #[]) (selected : Option String := none) :
    Except Diagnostic Source := do
  let ⟨_, ["llo", gen]⟩ :: rest := Parser.tokenize text |
    throw <| diagnostic .syntaxError "expected 'llo 1'"
  unless gen == toString ABI.generation do throw <| diagnostic .syntaxError "unsupported LLO generation"
  let mut defs ← definitions rest false
  for lib in libraries do defs := defs ++ (← definitions (Parser.tokenize lib) true)
  let mut entries := #[]
  let mut kernels := #[]
  let mut functions := #[]
  let mut locations := []
  for (d, loc) in defs do
    let "define" :: kind :: name :: _ := d.header | throw <| failAt loc.header "malformed definition"
    (symbol name).mapError (·.onLine loc.header)
    if (locations.lookup name).isSome then throw <| failAt loc.header s!"duplicate definition {name}"
    locations := (name, loc) :: locations
    match kind with
    | "kernel" => kernels := kernels.push d
    | "llo" =>
      if selected.isNone || selected == some name then entries := entries.push d
    | _ => functions := functions.push d
  let [entry] := entries.toList |
    throw <| diagnostic .invalidArgument (if entries.isEmpty then
      "missing selected distributed entry" else "select one entry with --entry=NAME")
  let (image, names) := (Image.mk entry kernels functions).select
  let remapped := locations.filterMap fun (n, loc) =>
    if n.startsWith "@llo.private." then (names.lookup n).map (·, loc) else some (n, loc)
  return ⟨image, remapped⟩

private def element (s : String) : Except Diagnostic Ty := do
  let ty ← tyOf s
  unless elementType ty do
    throw <| diagnostic .typeMismatch "array elements must be i8, i16, i32, i64, float or double"
  return ty

private def operand (regs : Names) (ty : Ty) (x : String) : Except Diagnostic Value := do
  if x.startsWith "%" then return .reg (← lookup regs x)
  return .lit (← literal ty x)

private def identifier (name : String) : Except Diagnostic Unit := do
  unless name.startsWith "%" && (decimalNat? (name.drop 1).toString).isSome do
    Parser.name '%' name
  if ["%size", "%rank", "%index", "%pid", "%nodes"].contains name ||
      name.endsWith ".len" || name.endsWith ".base" then
    throw <| diagnostic .invalidIdentifier s!"reserved name {name}"

private def items (words : List String) : List (List String) :=
  if words.isEmpty then [] else words.splitOn ","

private def parameter (kind : Kind) (ws : List String) : Except Diagnostic Param := do
  let (access, ty, name) ← match ws with
    | [s, name] =>
      if s.startsWith "&[" then pure (.read, (s.drop 1).toString, name)
      else pure (Access.scalar, s, name)
    | ["&", s, name] => pure (.read, s, name)
    | ["&mut", s, name] => pure (.mut, s, name)
    | ["&reduce", "(", op, ")", s, name] =>
      let some a := Access.all.find? (fun a => a.reducing && a.name == op) |
        throw <| diagnostic .invalidArgument s!"unknown reduction {op}"
      pure (a, s, name)
    | _ => throw <| diagnostic .syntaxError "expected a typed parameter"
  identifier name
  if access == .scalar then return ⟨name, ← tyOf ty, .scalar⟩
  if kind == .helper || (kind == .entry && access.reducing) then
    throw <| diagnostic .typeMismatch "invalid slice permission in function signature"
  unless ty.startsWith "[" && ty.endsWith "]" do
    throw <| diagnostic .typeMismatch "expected a one-dimensional slice [T]"
  let t ← element ((ty.drop 1).dropEnd 1).toString
  let fp := t matches .fp _
  if (fp && [.smax, .smin, .umax, .umin].contains access) ||
      (!fp && [.max, .min].contains access) then
    throw <| diagnostic .typeMismatch s!"invalid reduction {access.name} for {t}"
  return ⟨name, t, access⟩

private def resultTypes (ws : List String) : Except Diagnostic (Array Ty) := do
  if ws == ["void"] then return #[]
  unless !ws.isEmpty do throw <| diagnostic .syntaxError "expected ret void or a typed return value"
  let mut out := #[]
  for item in items ws do
    let [ty, _] := item | throw <| diagnostic .syntaxError "expected a typed return value"
    out := out.push (← tyOf ty)
  return out

def signature (d : Definition) (kind : Kind) : Except Diagnostic (Signature × Count) := do
  let "define" :: tag :: name :: "(" :: tail := d.header |
    throw <| diagnostic .syntaxError "expected a function definition"
  symbol name
  let (ws, sys) ← match kind, tag, tail.reverse with
    | .entry, "llo", "{" :: count :: "system" :: ")" :: rev => pure (rev.reverse, count)
    | .kernel, "kernel", "{" :: ")" :: rev => pure (rev.reverse, "")
    | .helper, _, "{" :: ")" :: rev => pure (rev.reverse, "")
    | _, _, _ => throw <| diagnostic .syntaxError "expected function parameters and system count for entry"
  let params ← (items ws).toArray.mapM (parameter kind)
  unless (params.toList.map Param.name).Nodup do throw <| diagnostic .duplicateName "duplicate parameter"
  let mut results := #[]
  let mut count := Count.size
  match kind with
  | .entry =>
    if sys != "%size" then
      if sys.startsWith "%" then
        let some i := params.findIdx? (·.name == sys) |
          throw <| diagnostic .invalidReference s!"undefined value {sys}"
        unless params[i]!.access == .scalar && params[i]!.ty == .int 64 do
          throw <| diagnostic .typeMismatch "system requires an i64 scalar parameter"
        count := .argument i
      else
        let n ← Parser.number sys (2^31-1)
        if n == 0 then throw <| diagnostic .invalidRange "logical process count must be positive"
        count := .fixed n
    let some ("ret" :: vs) := d.body.find? (·.head? == some "ret") |
      throw <| diagnostic .syntaxError "missing entry ret"
    results ← resultTypes vs
  | .kernel =>
    results := (params.filter (·.access.output)).map Param.ty
    if results.isEmpty then throw <| diagnostic .typeMismatch "kernel needs at least one output slice"
  | .helper => results := #[← tyOf tag]
  return (⟨name, params, results⟩, count)

private def typedValue (regs : Names) (ws : List String) : Except Diagnostic (Ty × Value) := do
  let bad := diagnostic .syntaxError "expected a typed scalar operand"
  let (t, x) ← match ws with
    | [t, x] => pure (t, x)
    | [t, nan, "(", payload, ")"] =>
      -- LLVM 23 prints NaN payloads with parentheses.
      unless ["nan", "snan", "-nan", "-snan", "+nan", "+snan"].contains nan do throw bad
      pure (t, nan ++ "(" ++ payload ++ ")")
    | _ => throw bad
  let ty ← tyOf t
  return (ty, ← operand regs ty x)

private def typedValues (regs : Names) (ws : List String) : Except Diagnostic (Array (Ty × Value)) := do
  return (← (items ws).mapM (typedValue regs)).toArray

private def stripParen (ws : List String) : Except Diagnostic (List String) := do
  let ")" :: rest := ws.reverse | throw <| diagnostic .syntaxError "missing closing parenthesis"
  return rest.reverse

private def expression (regs : Names) (functions : Array Signature) (rhs : List String) :
    Except Diagnostic Expr := do
  match rhs with
  | "call" :: t :: name :: "(" :: args =>
    let ty ← tyOf t
    let operands ← stripParen args
    let vals ← typedValues regs operands
    let some id := functions.findIdx? (·.name == name) |
      throw <| diagnostic .unknownWorker s!"unresolved {ty} function {name}"
    let f := functions[id]!
    unless f.results == #[ty] && f.params.map Param.ty == vals.map Prod.fst do
      throw <| diagnostic .typeMismatch s!"signature mismatch calling {name}"
    return .call id ty vals
  | [op, t, x, ",", y] =>
    if ["udiv", "urem", "sdiv", "srem"].contains op then
      let w ← SSA.Text.width t
      let a ← value regs w x
      let b ← value regs w y
      let signed := op.startsWith "s"
      if b == .lit 0 || (signed && a == .lit (SSA.signBit w) && b == .lit (SSA.mask w)) then
        throw <| diagnostic .invalidRange "invalid integer division"
      return .division signed (op.endsWith "rem") w a b
  | [op, t, x, "to", target] =>
    if op == "sitofp" || op == "uitofp" then
      let .fp dst ← tyOf target | throw <| diagnostic .typeMismatch "expected a floating destination type"
      let width ← SSA.Text.width t
      return .intToFP (op == "sitofp") width dst (← value regs width x)
  | "sqrt" :: _ =>
    throw <| diagnostic .unknownInstruction "expected a square root intrinsic" []
      (some "Use call float @llvm.sqrt.f32(float %x) or call double @llvm.sqrt.f64(double %x)")
  | op :: flag :: _ =>
    if ["exact", "nsw", "nuw"].contains flag then
      throw <| diagnostic .malformedInstruction s!"unsupported scalar operation flag '{flag}' on {op}" []
        (some "Use an unflagged operation. For a C loop try clang -O0 -fwrapv -S -emit-llvm")
  | _ => pure ()
  let e ← SSA.Text.expr regs rhs
  match e with
  | .binary op b _ y =>
    if [.shl, .lshr, .ashr].contains op then
      if let .lit n := y then
        if n.toNat >= b then
          throw <| diagnostic .invalidRange
            s!"invalid shift count in {String.intercalate " " rhs}" []
            (some s!"Use a {op.mnemonic} count from 0 through {b-1} for i{b}")
  | _ =>
    unless SSA.legal e do throw <| diagnostic .typeMismatch "invalid scalar operation or cast"
  return .pureOp e

private structure Scope where
  scalars : Names := {}
  handles : Names := {}
  -- The aggregate itself is not a scalar. Only extractvalue can name it.
  pairs : Std.HashMap String (Nat × Ty × Ty) := {}
  slots : Nat := 0

private def Scope.insert (s : Scope) (x : String) (handle : Bool) : Scope :=
  if handle then {s with handles := s.handles.insert x s.slots, slots := s.slots + 1}
  else {s with scalars := s.scalars.insert x s.slots, slots := s.slots + 1}

private def scopeOf (sig : Signature) (kind : Kind) (blocks : Array SSA.Text.Block) (labels : Names) :
    Except Diagnostic Scope := do
  let mut s : Scope := {}
  for p in sig.params do
    if labels.contains p.name then throw <| diagnostic .duplicateName s!"duplicate label {p.name}"
    if p.access == .scalar then s := s.insert p.name false
    else
      s := {s with scalars := s.scalars.insert (p.name ++ ".len") s.slots}
      s := s.insert p.name true
  if kind != .helper then s := s.insert (if kind == .entry then "%size" else "%index") false
  for b in blocks do
    for l in b.body do
      let ids := match l.words with
        | [left, ",", right, "=", "split", _, "at", _] => [(left, true), (right, true)]
        | dst :: "=" :: op :: tail =>
          [(dst, ["alloc", "merge", "launch"].contains op ||
            (op == "phi" && ["region", "ticket"].contains (tail.headD "")))]
        | _ => []
      for (x, isHandle) in ids do
        (identifier x).mapError (·.onLine l.number)
        if s.scalars.contains x || s.handles.contains x || s.pairs.contains x || labels.contains x then
          throw <| (diagnostic .duplicateName s!"duplicate SSA name {x}").onLine l.number
        if let _ :: "=" :: "call" :: "{" :: t :: "," :: u :: "}" :: _ := l.words then
          let fst ← (tyOf t).mapError (·.onLine l.number)
          let snd ← (tyOf u).mapError (·.onLine l.number)
          s := {s with pairs := s.pairs.insert x (s.slots, fst, snd), slots := s.slots + 2}
        else s := s.insert x isHandle
  return s

private def intrinsicCall (regs : Names) (dst : Nat) (results : Array Ty)
    (name : String) (rest : List String) : Except Diagnostic Action := do
  let operands ← stripParen rest
  let mut args := #[]
  let mut spellings := #[]
  let mut metadata := #[]
  for field in items operands do
    if let ["metadata", s] := field then
      unless args.size == 1 && s.startsWith "!\"" && s.endsWith "\"" do
        throw <| diagnostic .invalidArgument "expected literal conversion metadata after the first operand"
      metadata := metadata.push ((s.drop 2).dropEnd 1).toString
    else
      args := args.push (← typedValue regs field)
      spellings := spellings.push (String.join (field.drop 1))
  return .intrinsic dst (← Intrinsic.check name results args spellings.toList metadata.toList)

private def action (s : Scope) (kind : Kind) (functions kernels : Array Signature)
    (ws : List String) : Except Diagnostic Action := do
  let regs := s.scalars
  let handle := lookup s.handles
  match ws with
  | dst :: "=" :: "call" :: "{" :: _ :: "," :: _ :: "}" :: name :: "(" :: rest =>
    let some (id, fst, snd) := s.pairs[dst]? | throw <| diagnostic .syntaxError "expected a result pair"
    return ← intrinsicCall regs id #[fst, snd] name rest
  | [dst, "=", "extractvalue", "{", t, ",", u, "}", src, ",", idx] =>
    let some (id, fst, snd) := s.pairs[src]? |
      throw <| diagnostic .invalidReference s!"expected an intrinsic result pair, got {src}"
    unless (← tyOf t) == fst && (← tyOf u) == snd do
      throw <| diagnostic .typeMismatch s!"incorrect result pair type for {src}"
    let k ← Parser.number idx 1
    let v := Value.reg (id+k)
    -- An identity select preserves NaN bits and participates in the usual
    -- scalar dominance and startup-availability checks.
    let copy := match (if k == 0 then fst else snd) with
      | .int b => SSA.Expr.select b (.lit 1) v v
      | .fp ty => SSA.Expr.fpSelect ty (.lit 1) v v
    return .calc (← lookup regs dst) (.pureOp copy)
  | dst :: "=" :: "call" :: t :: name :: "(" :: rest =>
    if name.startsWith "@llvm." then
      return ← intrinsicCall regs (← lookup regs dst) #[← tyOf t] name rest
    return .calc (← lookup regs dst) (← expression regs functions ("call" :: t :: name :: "(" :: rest))
  | [dst, "=", "load", t, x, ",", i] =>
    if kind == .helper then throw <| diagnostic .unknownInstruction "calculation functions cannot access slices"
    return .load (← lookup regs dst) (← element t) (← handle x) (← value regs 64 i)
  | dst :: "=" :: op :: rest =>
    unless ["alloc", "merge", "launch"].contains op do
      return .calc (← lookup regs dst) (← expression regs functions (op :: rest))
  | _ => pure ()
  unless kind == .entry do throw <| diagnostic .unknownInstruction "expected a scalar calculation or load"
  match ws with
  | dst :: "=" :: "alloc" :: t :: n :: rest =>
    let ty ← element t
    let len ← value regs 64 n
    if let .lit x := len then
      if x == 0 || x.toNat >= 2^63 / (bitsFor ty / 8) then
        throw <| diagnostic .invalidRange "invalid allocation length"
    let init ← match rest with
      | [] => pure (.lit 0)
      | ["init", v] => operand regs ty v
      | _ => throw <| diagnostic .syntaxError "expected alloc T length [init value]"
    return .alloc (← handle dst) ty len init
  | [left, ",", right, "=", "split", x, "at", k] =>
    return .split (← handle left) (← handle right) (← handle x) (← value regs 64 k)
  | [dst, "=", "merge", l, ",", r] => return .merge (← handle dst) (← handle l) (← handle r)
  | dst :: "=" :: "launch" :: name :: "(" :: args =>
    if args.contains "%index" then
      throw <| diagnostic .invalidArgument "%index is local to a kernel" []
        (some "Read %index inside define kernel. Pass slices and uniform values to launch, for example launch @scale(%out, 0.125)")
    let some k := kernels.findIdx? (·.name == name) |
      throw <| diagnostic .unknownWorker s!"unknown kernel {name}"
    let params := kernels[k]!.params
    let xs := items (← stripParen args)
    unless xs.length == params.size do throw <| diagnostic .typeMismatch s!"wrong argument count for {name}"
    let mut actual := #[]
    for arg in xs, param in params do
      let [x] := arg | throw <| diagnostic .syntaxError "expected one launch argument"
      if param.access == .scalar then
        actual := actual.push (Argument.scalar param.ty (← operand regs param.ty x))
      else actual := actual.push (.slice (← handle x) param.ty param.access)
    return .launch (← handle dst) k actual
  | ["wait", t] =>
    let some id := s.handles[t]? | throw <| diagnostic .unknownTicket s!"unknown ticket {t}"
    return .wait id
  | ["release", x] => return .release (← handle x)
  | _ => throw <| diagnostic .unknownInstruction "unsupported LLO 1 entry instruction"

structure Positions where
  body : Array Nat
  term : Nat
  deriving Inhabited

/-- Source and decoded Image share precisely this parser. Ignore source
    positions when saving the Image, but retain them for local diagnostics. -/
def parseBody (d : Definition) (loc : Locations) (kind : Kind) (sig : Signature)
    (functions kernels : Array Signature) : Except Diagnostic (Function × Array Positions) := do
  let lines := d.body.toList.zipIdx.map fun (ws, i) => Line.mk (loc.body[i]?.getD 0) ws
  let bs ← SSA.Text.blocks lines "%entry"
  let labels ← SSA.Text.labels bs
  let s ← scopeOf sig kind bs labels
  let mut blocks := #[]
  let mut positions := #[]
  for b in bs do
    let mut phis := #[]
    let mut moves := #[]
    let mut body := #[]
    let mut rows := #[]
    for l in b.body do
      if let dst :: "=" :: "phi" :: t :: xs := l.words then
        unless body.isEmpty do throw <| failAt l.number "phi must precede the block body"
        if t == "region" || t == "ticket" then
          unless kind == .entry do throw <| failAt l.number "linear phi outside distributed entry"
          let incoming ← (SSA.Text.incoming labels xs).mapError (·.onLine l.number)
          let src ← incoming.mapM fun (i, x) => do
            return (i, ← (lookup s.handles x).mapError (·.onLine l.number))
          moves := moves.push (Move.mk (← lookup s.handles dst) (t == "ticket") src)
        else
          phis := phis.push (← (SSA.Text.phi s.scalars labels dst t xs).mapError (·.onLine l.number))
      else
        body := body.push (← (action s kind functions kernels l.words).mapError (·.onLine l.number))
        rows := rows.push l.number
    let (exit, results) ← if let "ret" :: vs := b.term.words then do
        let values ← if vs == ["void"] then pure #[] else
          (typedValues s.scalars vs).mapError (·.onLine b.term.number)
        unless !vs.isEmpty && values.map Prod.fst == sig.results do
          let types := if sig.results.isEmpty then "void" else String.intercalate ", " (sig.results.toList.map toString)
          throw <| (diagnostic .typeMismatch s!"expected ret {types}").onLine b.term.number
        pure (SSA.Exit.ret, values)
      else do
        let term ← (SSA.Text.terminator s.scalars labels b.term.words).mapError (·.onLine b.term.number)
        pure (term, #[])
    blocks := blocks.push (Block.mk phis moves body exit results rows)
    positions := positions.push (Positions.mk rows b.term.number)
  return (⟨sig, s.slots, blocks⟩, positions)

end LLVOS.LLO1
