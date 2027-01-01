module

public import LLVOS.Parser
public import LLVOS.SSA.Check
public import Std.Data.HashMap.Basic

public section

namespace LLVOS.SSA.Text
open Parser (Line)

/-- LLO and LLVM IR share the numeric SSA grammar, with different names
    for the IEEE formats. Do not extend the LLVM reader's vocabulary. -/
def numericToken : String → String
  | "f32" => "float"
  | "f64" => "double"
  | other => other

abbrev Names := Std.HashMap String Nat

structure Block where
  name : String
  body : Array Line
  term : Line

def syntaxAt (l : Line) (s : String) := (diagnostic .syntaxError s).onLine l.number

def brackets (ws : List String) : List String :=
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

def signatureType (s : String) : Except Diagnostic ScalarType :=
  match s with
  | "float" => .ok .f32
  | "double" => .ok .f64
  | "i64" => .ok .i64
  | _ => .error <| diagnostic .typeMismatch s!"expected i64, float or double, got {s}"

private def floatType (s : String) : Except Diagnostic ScalarType := do
  let t ← signatureType s
  unless t.isFloat do throw <| diagnostic .typeMismatch s!"expected float or double, got {s}"
  return t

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
  | "udiv" => some .udiv | "urem" => some .urem
  | "shl" => some .shl | "lshr" => some .lshr | "ashr" => some .ashr
  | _ => none

def predicate? : String → Option Predicate
  | "eq" => some .eq | "ne" => some .ne
  | "ult" => some .ult | "ule" => some .ule | "ugt" => some .ugt | "uge" => some .uge
  | "slt" => some .slt | "sle" => some .sle | "sgt" => some .sgt | "sge" => some .sge
  | _ => none

def scalar (op : String) : Bool :=
  (binary? op).isSome || (Parser.fpOp? op).isSome ||
    ["call", "icmp", "select", "zext", "trunc", "sext", "fcmp", "sqrt", "uitofp", "fpext", "fptrunc"].contains op

/-- Diagnose shifts at the original source line, before numeric SSA erases names. -/
def checkShift (dst : String) (rhs : List String) : Except Diagnostic Unit := do
  let [op, ty, x, ",", y] := rhs | return
  unless ["shl", "lshr", "ashr"].contains op do return
  let bits ← width ty
  match literal bits y with
  | .ok n => if n.toNat < bits then return
  | .error _ => pure ()
  throw <| Parser.shiftError dst op ty x y bits

def expr (regs : Names) (rhs : List String) : Except Diagnostic Expr := do
  match rhs with
  | ["call", out, fn, "(", ty, x, ")"] =>
    let t ← floatType ty
    unless out == ty && fn == s!"@llvm.sqrt.{t}" do
      throw <| diagnostic .unknownInstruction "expected a matching llvm.sqrt.f32 or llvm.sqrt.f64 call"
    return .sqrt t (← scalarValue regs t x)
  | ["sqrt", ty, x] =>
    let t ← floatType ty
    return .sqrt t (← scalarValue regs t x)
  | ["fcmp", pred, ty, a, ",", b] =>
    let some p := fpPredicate? pred | throw <| diagnostic .unknownInstruction s!"unsupported fcmp predicate {pred}"
    let t ← floatType ty
    return .fcmp p t (← scalarValue regs t a) (← scalarValue regs t b)
  | ["icmp", pred, ty, a, ",", b] =>
    let some p := predicate? pred | throw <| diagnostic .unknownInstruction s!"unknown icmp predicate {pred}"
    let t ← width ty
    return .cmp p t (← value regs t a) (← value regs t b)
  | ["select", "i1", c, ",", t, x, ",", u, y] =>
    unless t == u do throw <| diagnostic .typeMismatch "select requires matching types"
    if t == "float" || t == "double" then
      let ty ← floatType t
      return .fpSelect ty (← value regs 1 c) (← scalarValue regs ty x) (← scalarValue regs ty y)
    let b ← width t
    return .select b (← value regs 1 c) (← value regs b x) (← value regs b y)
  | [op, ty, a, ",", b] =>
    if let some fp := Parser.fpOp? op then
      let t ← floatType ty
      return .fp fp t (← scalarValue regs t a) (← scalarValue regs t b)
    let some op := binary? op | throw <| diagnostic .unknownInstruction s!"unsupported computation {op}"
    let t ← width ty
    let e := Expr.binary op t (← value regs t a) (← value regs t b)
    if (op == .udiv || op == .urem) && !legal false e then
      throw <| diagnostic .invalidArgument "division requires a nonzero i64 literal divisor" [b]
        (some "Use a nonzero i64 literal or a slice kernel for a checked dynamic divisor")
    return e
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
  if ty == "float" || ty == "double" then
    let t ← floatType ty
    let inputs ← (← incoming lbl xs).mapM fun (j, x) => do return (j, ← scalarValue regs t x)
    return ⟨← lookup regs dst, .fp t, inputs.toArray⟩
  let b ← width ty
  let inputs ← (← incoming lbl xs).mapM fun (j, x) => do return (j, ← value regs b x)
  return ⟨← lookup regs dst, .int b, inputs.toArray⟩

private def casesOf (lbl : Names) (ty : String) (bits : Nat) :
    List String → Except Diagnostic (List (UInt64 × Nat))
  | ["]"] => pure []
  | t :: k :: "," :: "label" :: d :: tail => do
    unless t == ty do throw <| diagnostic .typeMismatch "switch case type mismatch"
    return (← literal bits k, ← lookup lbl d) :: (← casesOf lbl ty bits tail)
  | _ => .error <| diagnostic .syntaxError "expected switch case TYPE VALUE, label %block"

def terminator (regs lbl : Names) (ws : List String) : Except Diagnostic Exit := do
  match ws with
  | ["ret", "void"] => return .ret none
  | ["ret", "i64", x] => return .ret (some (← value regs 64 x))
  | ["br", "label", d] => return .jump (← lookup lbl d)
  | ["br", "i1", x, ",", "label", t, ",", "label", f] =>
    return .branch (← value regs 1 x) (← lookup lbl t) (← lookup lbl f)
  | "switch" :: ty :: x :: "," :: "label" :: d :: "[" :: cs =>
    let b ← width ty
    return .switch b (← value regs b x) (← lookup lbl d) (← casesOf lbl ty b cs).toArray
  | _ => throw <| diagnostic .malformedInstruction s!"invalid terminator: {String.intercalate " " ws}"

def defineName (regs lbl : Names) (dst : String) : Except Diagnostic Names := do
  unless dst.startsWith "%" && dst != "%" do throw <| diagnostic .invalidIdentifier s!"expected %name, got {dst}"
  if regs.contains dst || lbl.contains dst then throw <| diagnostic .duplicateName s!"duplicate SSA name {dst}" [dst]
  return regs.insert dst regs.size

/-- LLVM has already parsed and verified the containing module. Rebuild
    only our closed, effect-free set of numeric operations and check it
    again, so a decoded worker never trusts the optimizer or source text. -/
def worker (arg : String) (input output : ScalarType) (extra : Array (String × ScalarType)) (bs : Array Block)
    (checkAttributes : Names → Graph → Except Diagnostic Unit := fun _ _ => pure ()) :
    Except Diagnostic Worker := do
  let lbl ← labels bs
  let mut regs ← defineName {} lbl arg
  for (name, _) in extra do regs ← defineName regs lbl name
  for b in bs do
    for l in b.body do
      let dst :: "=" :: _ := l.words |
        throw <| syntaxAt l s!"side effects are not allowed in a worker: {l.words.headD ""}"
      regs ← l.check <| defineName regs lbl dst
  let mut g : Graph := #[]
  for b in bs do
    let mut phis := #[]
    let mut code := #[]
    for l in b.body do
      let dst :: "=" :: rhs := l.words | throw <| syntaxAt l "expected computation"
      if let "phi" :: ty :: xs := rhs then
        unless code.isEmpty do throw <| syntaxAt l "phi must precede all other instructions"
        phis := phis.push (← l.check (phi regs lbl dst ty xs))
      else
        let e ← l.check (expr regs rhs)
        if !legal false e then
          if let .binary _ bits _ _ := e then
            if let [op, ty, x, ",", y] := rhs then
              let d := Parser.shiftError dst op ty x y bits
              throw { d with reason := s!"in block {b.name}, {d.reason}" }
        code := code.push (← lookup regs dst, e)
    let term ← b.term.check <| match b.term.words with
      | ["ret", ty, v] => do
        unless ty == output.llvm do throw <| diagnostic .typeMismatch "incorrect worker return type"
        return Exit.ret (some (← scalarValue regs output v))
      | _ => terminator regs lbl b.term.words
    g := g.push ⟨phis, code, term⟩
  let w := { Worker.identity with graph? := some g, input, output, extra := extra.map Prod.snd }
  discard <| (validateInputs g false w.params output).mapError (diagnostic .invalidArgument ·)
  -- Source promises can be discharged only while SSA names are still available.
  checkAttributes regs g
  return w

end LLVOS.SSA.Text
