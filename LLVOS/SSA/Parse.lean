module

public import LLVOS.Parser
public import LLVOS.SSA.Check
public import Std.Data.HashMap.Basic

public section

namespace LLVOS.SSA.Text
open Parser (Line)

abbrev Names := Std.HashMap String Nat

structure Block where
  name : String
  body : Array Line
  term : Line

def syntaxAt (l : Line) (s : String) := (diagnostic .syntaxError s).onLine l.number

private def brackets (ws : List String) : List String :=
  ws.flatMap fun w =>
    if !w.contains '"' && (w.contains '[' || w.contains ']') then
      (((w.replace "[" " [ ").replace "]" " ] ").splitOn " ").filter (· != "")
    else [w]

private def finish (name : String) (body : Array Line) (endLine : Nat) : Except Diagnostic Block := do
  let some term := body.back? |
    throw <| (diagnostic .syntaxError s!"empty block {name}").onLine endLine
  unless ["ret", "br", "switch"].contains (term.words.headD "") do
    throw <| syntaxAt term s!"missing terminator in block {name}"
  return ⟨name, body.pop, term⟩

def blocks (lines : List Line) (implicitName : String := "%0") : Except Diagnostic (Array Block) := do
  let mut out := #[]
  let mut name := none
  let mut body : Array Line := #[]
  let mut continued : Option Line := none
  for l in lines do
    let mut line := { l with words := brackets l.words }
    if let some prev := continued then
      line := { prev with words := prev.words ++ line.words }
      continued := none
    let tail := line.words.getLast?
    let split := line.words.head? == some "br" || line.words[2]? == some "phi"
    if (line.words.head? == some "switch" && tail != some "]") ||
        (split && (tail == some "," || tail == some "[")) then
      continued := some line
      continue
    if let [label] := line.words then
      if label.endsWith ":" then
        if name.isSome || !body.isEmpty then
          out := out.push (← finish (name.getD implicitName) body line.number)
        name := some ("%" ++ (label.dropEnd 1).toString)
        body := #[]
        continue
    if let some prev := body.back? then
      if ["ret", "br", "switch"].contains (prev.words.headD "") then
        throw <| syntaxAt line "expected a label after terminator"
    body := body.push line
  if let some l := continued then throw <| syntaxAt l "unterminated control instruction"
  return out.push (← finish (name.getD implicitName) body ((lines.getLast?.map (·.number)).getD 1))

def labels (bs : Array Block) : Except Diagnostic Names := do
  let mut names : Names := {}
  for b in bs, i in [:bs.size] do
    if names.contains b.name || b.name == "%" then
      throw <| syntaxAt b.term s!"duplicate or empty block label {b.name}"
    names := names.insert b.name i
  return names

def width (s : String) : Except Diagnostic Nat := do
  if s.startsWith "i" then
    if let some n := decimalNat? (s.drop 1).toString then
      if validWidth n then return n
  throw <| diagnostic .typeMismatch s!"expected an integer type i1..i64, got {s}"

def literal (bits : Nat) (s : String) : Except Diagnostic UInt64 := do
  if bits == 1 && s == "true" then return 1
  if bits == 1 && s == "false" then return 0
  let neg := s.startsWith "-"
  let n ← Parser.number (if neg then (s.drop 1).toString else s)
    (if neg then 2^(bits-1) else 2^bits-1)
  return if neg && n != 0 then (2^bits - n).toUInt64 else n.toUInt64

def lookup (names : Names) (s : String) : Except Diagnostic Nat := do
  let some id := names[s]? | throw <| diagnostic .invalidReference s!"undefined value or label {s}" [s]
  return id

def value (names : Names) (b : Nat) (s : String) : Except Diagnostic Value := do
  if s.startsWith "%" then return .reg (← lookup names s)
  return .lit (← literal b s)

def signatureType (s : String) : Except Diagnostic ScalarType := do
  match s with
  | "i64" => return .i64
  | "float" => return .f32
  | "double" => return .f64
  | "f32" | "f64" =>
    let t := if s == "f32" then "float" else "double"
    throw <| diagnostic .typeMismatch s!"invalid floating-point type {s}" []
      (some s!"Use {t} for operand and result types. Keep .{s} in intrinsic names such as @llvm.sqrt.{s}")
  | _ => throw <| diagnostic .typeMismatch s!"expected i64, float or double, got {s}"

private def floatType (s : String) : Except Diagnostic ScalarType := do
  let t ← signatureType s
  unless t.isFloat do throw <| diagnostic .typeMismatch s!"expected float or double, got {s}"
  return t

def tyOf (s : String) : Except Diagnostic Ty := do
  if s.startsWith "i" then return .int (← width s)
  return .fp (← floatType s)

private def scalarValue (regs : Names) (ty : ScalarType) (s : String) : Except Diagnostic Value := do
  if ty == .i64 then return ← value regs 64 s
  if s.startsWith "%" then return .reg (← lookup regs s)
  return .lit (← Parser.llvmFloatLiteral ty s)

private def fpPredicate? : String → Option FCmp
  | "false" => some .never | "true" => some .always
  | "oeq" => some .oeq | "ogt" => some .ogt | "oge" => some .oge
  | "olt" => some .olt | "ole" => some .ole | "one" => some .one
  | "ord" => some .ord | "uno" => some .uno
  | "ueq" => some .ueq | "ugt" => some .ugt | "uge" => some .uge
  | "ult" => some .ult | "ule" => some .ule | "une" => some .une
  | _ => none

def binary? : String → Option Binary
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul
  | "and" => some .band | "or" => some .bor | "xor" => some .bxor
  | "shl" => some .shl | "lshr" => some .lshr | "ashr" => some .ashr
  | _ => none

def predicate? : String → Option Predicate
  | "eq" => some .eq | "ne" => some .ne
  | "ult" => some .ult | "ule" => some .ule | "ugt" => some .ugt | "uge" => some .uge
  | "slt" => some .slt | "sle" => some .sle | "sgt" => some .sgt | "sge" => some .sge
  | _ => none

def expr (regs : Names) (rhs : List String) : Except Diagnostic Expr := do
  match rhs with
  | ["fcmp", pred, ty, a, ",", b] =>
    let some p := fpPredicate? pred | throw <| diagnostic .unknownInstruction s!"unsupported fcmp predicate {pred}"
    let t ← floatType ty
    return .fcmp p t (← scalarValue regs t a) (← scalarValue regs t b)
  | ["icmp", pred, ty, a, ",", b] =>
    let some p := predicate? pred | throw <| diagnostic .unknownInstruction s!"unknown icmp predicate {pred}"
    let t ← width ty
    return .cmp p t (← value regs t a) (← value regs t b)
  | ["select", "i1", c, ",", t, x, ",", u, y] =>
    unless t == u do
      throw <| diagnostic .typeMismatch "select requires matching types" []
        (some "Use the same type on both arms, for example select i1 %c, double 0.0, double %x")
    match ← tyOf t with
    | .fp ty => return .fpSelect ty (← value regs 1 c) (← scalarValue regs ty x) (← scalarValue regs ty y)
    | .int b => return .select b (← value regs 1 c) (← value regs b x) (← value regs b y)
  | [op, ty, a, ",", b] =>
    if let some fp := Parser.fpOp? op then
      let t ← floatType ty
      return .fp fp t (← scalarValue regs t a) (← scalarValue regs t b)
    let some op := binary? op | throw <| diagnostic .unknownInstruction s!"unsupported computation {op}"
    let t ← width ty
    return .binary op t (← value regs t a) (← value regs t b)
  | [op, ty, arg, "to", out] =>
    if ["uitofp", "fpext", "fptrunc"].contains op then
      let src ← signatureType ty
      let dst ← floatType out
      let expected := if src == .i64 then "uitofp" else if src == .f32 then "fpext" else "fptrunc"
      unless op == expected && src != dst do
        throw <| diagnostic .typeMismatch s!"unsupported conversion {op} {ty} to {out}"
      return .fpCast src dst (← scalarValue regs src arg)
    let conv ← match op with
      | "zext" => pure Cast.zext | "trunc" => pure Cast.trunc | "sext" => pure Cast.sext
      | _ => throw <| diagnostic .unknownInstruction s!"unsupported cast {op}"
    let t ← width ty
    return .cast conv t (← width out) (← value regs t arg)
  | _ => throw <| diagnostic .malformedInstruction s!"unsupported scalar operation or flags: {String.intercalate " " rhs}"

def incoming (lbl : Names) : List String → Except Diagnostic (List (Nat × String))
  | ["[", v, ",", pred, "]"] => do return [(← lookup lbl pred, v)]
  | "[" :: v :: "," :: pred :: "]" :: "," :: rest => do
    return (← lookup lbl pred, v) :: (← incoming lbl rest)
  | _ => .error <| diagnostic .syntaxError "expected phi [ VALUE, %predecessor ], ..."

def phi (regs lbl : Names) (dst ty : String) (xs : List String) : Except Diagnostic Phi := do
  let t ← tyOf ty
  let parse := match t with
    | .fp f => scalarValue regs f
    | .int b => value regs b
  let inputs ← (← incoming lbl xs).mapM fun (j, x) => do return (j, ← parse x)
  return ⟨← lookup regs dst, t, inputs.toArray⟩

private def casesOf (lbl : Names) (ty : String) (bits : Nat) :
    List String → Except Diagnostic (List (UInt64 × Nat))
  | ["]"] => pure []
  | t :: k :: "," :: "label" :: d :: tail => do
    unless t == ty do throw <| diagnostic .typeMismatch "switch case type mismatch"
    return (← literal bits k, ← lookup lbl d) :: (← casesOf lbl ty bits tail)
  | _ => .error <| diagnostic .syntaxError "expected switch case TYPE VALUE, label %block"

def terminator (regs lbl : Names) (ws : List String) : Except Diagnostic Exit := do
  match ws with
  | ["br", "label", d] => return .jump (← lookup lbl d)
  | ["br", "i1", x, ",", "label", t, ",", "label", f] =>
    return .branch (← value regs 1 x) (← lookup lbl t) (← lookup lbl f)
  | "switch" :: ty :: x :: "," :: "label" :: d :: "[" :: cs =>
    let b ← width ty
    return .switch b (← value regs b x) (← lookup lbl d) (← casesOf lbl ty b cs).toArray
  | _ => throw <| diagnostic .malformedInstruction s!"invalid terminator: {String.intercalate " " ws}"

end LLVOS.SSA.Text
