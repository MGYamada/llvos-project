module

public import LLVOS.SSA.Parse
public import LLVOS.LLO1.IntrinsicFormat

public section

/-! Intrinsics are checked calls, never external symbol lookups from an
Image. The LLVM importer uses a generated list of these same base names.
Only overloads of LLO scalar types and pairs of scalars are admitted. -/
namespace LLVOS.LLO1.Intrinsic
open SSA (Ty Value)

inductive Op where
  | sqrt | sin | cos | tan | asin | acos | atan | atan2 | sinh | cosh | tanh
  | exp | exp2 | exp10 | log | log2 | log10 | pow | powi | ldexp
  | fma | fmuladd | fabs | copysign | floor | ceil | trunc | round | roundeven | rint | nearbyint
  | minimum | maximum | minnum | maxnum | minimumnum | maximumnum
  | canonicalize | fence | isFPClass | lround | llround | lrint | llrint | fptosiSat | fptouiSat
  | fptruncRound | pack | unpack
  | sincos | sincospi | modf | frexp
  | bswap | bitreverse | ctpop | ctlz | cttz | fshl | fshr | clmul | pext | pdep
  | abs | smin | smax | umin | umax | scmp | ucmp
  | saddSat | uaddSat | ssubSat | usubSat | sshlSat | ushlSat
  | smulFix | umulFix | sdivFix | udivFix | smulFixSat | umulFixSat | sdivFixSat | udivFixSat
  | saddOverflow | uaddOverflow | ssubOverflow | usubOverflow | smulOverflow | umulOverflow
  | expect | probability | copy
  deriving DecidableEq, Repr, Inhabited

def catalog : List (String × Op) := [
  ("sqrt", .sqrt), ("sin", .sin), ("cos", .cos), ("tan", .tan), ("asin", .asin),
  ("acos", .acos), ("atan", .atan), ("atan2", .atan2), ("sinh", .sinh), ("cosh", .cosh),
  ("tanh", .tanh), ("exp", .exp), ("exp2", .exp2), ("exp10", .exp10), ("log", .log),
  ("log2", .log2), ("log10", .log10), ("pow", .pow), ("powi", .powi), ("ldexp", .ldexp),
  ("fma", .fma), ("fmuladd", .fmuladd), ("fabs", .fabs), ("copysign", .copysign),
  ("floor", .floor), ("ceil", .ceil), ("trunc", .trunc), ("round", .round),
  ("roundeven", .roundeven), ("rint", .rint), ("nearbyint", .nearbyint),
  ("minimum", .minimum), ("maximum", .maximum), ("minnum", .minnum), ("maxnum", .maxnum),
  ("minimumnum", .minimumnum), ("maximumnum", .maximumnum), ("canonicalize", .canonicalize),
  ("arithmetic.fence", .fence), ("is.fpclass", .isFPClass),
  ("lround", .lround), ("llround", .llround), ("lrint", .lrint), ("llrint", .llrint),
  ("fptosi.sat", .fptosiSat), ("fptoui.sat", .fptouiSat),
  ("fptrunc.round", .fptruncRound), ("convert.to.arbitrary.fp", .pack),
  ("convert.from.arbitrary.fp", .unpack),
  ("sincos", .sincos), ("sincospi", .sincospi), ("modf", .modf), ("frexp", .frexp),
  ("bswap", .bswap), ("bitreverse", .bitreverse), ("ctpop", .ctpop),
  ("ctlz", .ctlz), ("cttz", .cttz), ("fshl", .fshl), ("fshr", .fshr),
  ("clmul", .clmul), ("pext", .pext), ("pdep", .pdep), ("abs", .abs),
  ("smin", .smin), ("smax", .smax), ("umin", .umin), ("umax", .umax),
  ("scmp", .scmp), ("ucmp", .ucmp), ("sadd.sat", .saddSat), ("uadd.sat", .uaddSat),
  ("ssub.sat", .ssubSat), ("usub.sat", .usubSat), ("sshl.sat", .sshlSat), ("ushl.sat", .ushlSat),
  ("smul.fix", .smulFix), ("umul.fix", .umulFix), ("sdiv.fix", .sdivFix), ("udiv.fix", .udivFix),
  ("smul.fix.sat", .smulFixSat), ("umul.fix.sat", .umulFixSat),
  ("sdiv.fix.sat", .sdivFixSat), ("udiv.fix.sat", .udivFixSat),
  ("sadd.with.overflow", .saddOverflow), ("uadd.with.overflow", .uaddOverflow),
  ("ssub.with.overflow", .ssubOverflow), ("usub.with.overflow", .usubOverflow),
  ("smul.with.overflow", .smulOverflow), ("umul.with.overflow", .umulOverflow),
  ("expect", .expect), ("expect.with.probability", .probability), ("ssa.copy", .copy)]

/-- Only literal numeric controls are supported. Metadata references,
arbitrary strings and dynamic floating-point environments are excluded. -/
inductive Conversion where
  | none
  | truncate (mode : Rounding)
  | pack (format : Format) (mode : Rounding)
  | unpack (format : Format)
  deriving Inhabited

structure Call where
  op : Op
  name : String
  results : Array Ty
  args : Array (Ty × Value)
  metadata : List String
  conversion : Conversion
  deriving Inhabited

def typeName (ts : Array Ty) : String :=
  if ts.size == 1 then toString ts[0]!
  else "{ " ++ String.intercalate ", " (ts.toList.map toString) ++ " }"

def withMetadata (metadata args : List String) (types := false) : List String :=
  if metadata.isEmpty then args
  else
    let extra := metadata.map fun s => if types then "metadata" else s!"metadata !\"{s}\""
    args.take 1 ++ extra ++ args.drop 1

def Op.fixed : Op → Bool
  | .smulFix | .umulFix | .sdivFix | .udivFix | .smulFixSat | .umulFixSat
  | .sdivFixSat | .udivFixSat => true
  | _ => false

def Op.signedFixed : Op → Bool
  | .smulFix | .sdivFix | .smulFixSat | .sdivFixSat => true
  | _ => false

def Op.divFixed : Op → Bool
  | .sdivFix | .udivFix | .sdivFixSat | .udivFixSat => true
  | _ => false

def Op.saturatingFixed : Op → Bool
  | .smulFixSat | .umulFixSat | .sdivFixSat | .udivFixSat => true
  | _ => false

def signed (width : Nat) (x : UInt64) : Int :=
  (SSA.signExtend width x).toInt64.toInt

def word (width : Nat) (x : Int) : UInt64 :=
  (x % (2^width : Int)).toNat.toUInt64

def clamp (isSigned : Bool) (width : Nat) (x : Int) : Int :=
  let high := (2 : Int) ^ (if isSigned then width-1 else width)
  max (if isSigned then -high else 0) (min (high-1) x)

/-- Use the same exact intermediate and rounding rule for constants during
checking and for dynamic values in the reference interpreter. -/
def Op.fixedValue (op : Op) (b : Nat) (x y : UInt64) (scale : Nat) : Except ABI.Fault UInt64 := do
  if op.divFixed && y == 0 then throw .division
  let decode := fun (v : UInt64) => if op.signedFixed then signed b v else Int.ofNat v.toNat
  let a := decode x
  let d := decode y
  let factor := (2 : Int)^scale
  let raw := if op.divFixed then (a * factor).tdiv d else (a * d).tdiv factor
  let result := clamp op.signedFixed b raw
  if !op.saturatingFixed && raw != result then throw .intrinsic
  return word b result

/-- LLVM overload suffixes describe the independent types in the signature.
Reconstruct the entire prototype, including result-only overloads. -/
private def signature? (op : Op) (types : List Ty) : Option (Array Ty × Array Ty) := do
  match types with
  | [.fp .f32, .fp .f64] =>
    guard (op == .fptruncRound)
    return (#[.fp .f32], #[.fp .f64])
  | [t@(.fp _)] =>
    match op with
    | .sqrt | .sin | .cos | .tan | .asin | .acos | .atan | .sinh | .cosh | .tanh
    | .exp | .exp2 | .exp10 | .log | .log2 | .log10 | .fabs | .floor | .ceil
    | .trunc | .round | .roundeven | .rint | .nearbyint | .canonicalize | .fence | .copy =>
      return (#[t], #[t])
    | .atan2 | .pow | .copysign | .minimum | .maximum | .minnum | .maxnum
    | .minimumnum | .maximumnum => return (#[t], #[t, t])
    | .fma | .fmuladd => return (#[t], #[t, t, t])
    | .isFPClass => return (#[.int 1], #[t, .int 32])
    | .sincos | .sincospi | .modf => return (#[t, t], #[t])
    | _ => none
  | [t@(.fp _), i@(.int _)] =>
    match op with
    | .powi | .ldexp => return (#[t], #[t, i])
    | .unpack => return (#[t], #[i])
    | .frexp => return (#[t, i], #[t])
    | _ => none
  | [i@(.int _), t@(.fp _)] =>
    match op with
    | .lround | .llround | .lrint | .llrint | .fptosiSat | .fptouiSat => return (#[i], #[t])
    | .pack => return (#[i], #[t, .int 1])
    | _ => none
  | [r@(.int b), t@(.int _)] =>
    guard (b ≥ 2 && (op == .scmp || op == .ucmp))
    return (#[r], #[t, t])
  | [t@(.int b)] =>
    match op with
    | .bswap =>
      guard (b % 16 == 0)
      return (#[t], #[t])
    | .bitreverse | .ctpop | .copy => return (#[t], #[t])
    | .ctlz | .cttz | .abs => return (#[t], #[t, .int 1])
    | .fshl | .fshr => return (#[t], #[t, t, t])
    | .clmul | .pext | .pdep | .smin | .smax | .umin | .umax
    | .saddSat | .uaddSat | .ssubSat | .usubSat | .sshlSat | .ushlSat | .expect =>
      return (#[t], #[t, t])
    | .probability => return (#[t], #[t, t, .fp .f64])
    | .saddOverflow | .uaddOverflow | .ssubOverflow | .usubOverflow
    | .smulOverflow | .umulOverflow => return (#[t, .int 1], #[t, t])
    | _ =>
      guard op.fixed
      return (#[t], #[t, t, .int 32])
  | _ => none

private def suffix? (s : String) : Option Ty := do
  if s == "f32" then return .fp .f32
  if s == "f64" then return .fp .f64
  let .ok b := SSA.Text.width s | none
  guard (s == s!"i{b}")
  return .int b

def Op.forbidden? (op : Op) (bits : Nat) : Option UInt64 :=
  match op with
  | .abs => some (SSA.signBit bits)
  | .ctlz | .cttz => some 0
  | _ => none

private def checkMetadata (op : Op) (types : List Ty) (metadata : List String) :
    Except Diagnostic Conversion := do
  let mode := fun s => do
    let some r := roundingModes.lookup s |
      throw <| diagnostic .invalidArgument s!"unsupported rounding mode {s}"
    pure r
  let encoding := fun s => do
    let some f := formats.lookup s |
      throw <| diagnostic .invalidArgument s!"unsupported floating-point format {s}"
    unless types.contains (.int f.bits) do
      throw <| diagnostic .typeMismatch s!"{s} requires an i{f.bits} encoding"
    pure f
  match op, metadata with
  | .fptruncRound, [r] => return .truncate (← mode r)
  | .pack, [s, r] => return .pack (← encoding s) (← mode r)
  | .unpack, [s] => return .unpack (← encoding s)
  | .fptruncRound, _ | .pack, _ | .unpack, _ =>
    throw <| diagnostic .invalidArgument "missing or invalid conversion metadata"
  | _, [] => return .none
  | _, _ => throw <| diagnostic .invalidArgument "unexpected intrinsic metadata"

private def checkArgs (c : Call) : Except Diagnostic Unit := do
  let literal (i : Nat) : Except Diagnostic UInt64 := do
    let position := if i == 0 then 1 else i + c.metadata.length + 1
    let .lit w := c.args[i]!.2 |
      throw <| diagnostic .invalidArgument s!"argument {position} of {c.name} must be an immediate constant"
    pure w
  let rangeError := fun reason => diagnostic .invalidRange s!"{c.name}: {reason}"
  if c.op == .isFPClass then
    if (← literal 1) > 1023 then throw <| rangeError "invalid floating-point class mask"
  if let .pack f mode := c.conversion then
    let sat ← literal 1
    if let (.fp t, .lit x) := c.args[0]! then
      if let .error fault := f.pack mode (sat == 1) t x then throw <| rangeError fault.message
  if c.op == .probability then
    let p := Float.ofBits (← literal 2)
    unless 0.0 ≤ p && p ≤ 1.0 do throw <| rangeError "probability must be in [0,1]"
  if let .int b := c.args[0]!.1 then
    if let some forbidden := c.op.forbidden? b then
      if (← literal 1) == 1 && c.args[0]!.2 == .lit forbidden then
        throw <| rangeError "invalid intrinsic operand (poison)"
    if c.op == .sshlSat || c.op == .ushlSat then
      if let .lit n := c.args[1]!.2 then
        if n.toNat ≥ b then throw <| rangeError "invalid shift count"
    if c.op.fixed then
      let scale := (← literal 2).toNat
      if scale > b || (c.op.signedFixed && scale == b) then
        throw <| rangeError "invalid fixed-point scale"
      if c.op.divFixed && c.args[1]!.2 == .lit 0 then
        throw <| rangeError "invalid integer division"
      if let (.lit x, .lit y) := (c.args[0]!.2, c.args[1]!.2) then
        if let .error fault := c.op.fixedValue b x y scale then
          throw <| rangeError fault.message

def check (name : String) (results : Array Ty) (args : Array (Ty × Value))
    (spellings metadata : List String) :
    Except Diagnostic Call := do
  let bad := diagnostic .typeMismatch s!"invalid intrinsic overload {name}"
  unless name.startsWith "@llvm." do throw bad
  let parts := ((name.drop 6).toString.splitOn ".").reverse
  let last :: tail := parts | throw bad
  let some ty := suffix? last | throw <| diagnostic .unknownInstruction s!"unsupported intrinsic {name}"
  let (base, types) := match tail with
    | next :: more => match suffix? next with
      | some t => (more, [t, ty])
      | none => (tail, [ty])
    | [] => (tail, [ty])
  let key := String.intercalate "." base.reverse
  let some op := catalog.lookup key |
    throw <| diagnostic .unknownInstruction s!"unsupported intrinsic {name}"
  let some (outputs, inputs) := signature? op types | throw bad
  let conversion ← checkMetadata op types metadata
  unless results == outputs && args.map Prod.fst == inputs do
    let expected := inputs.mapIdx fun i t =>
      let x := spellings[i]?.getD (if t == .int 1 then "false" else "%x")
      s!"{t} {x}"
    let params := String.intercalate ", " (withMetadata metadata expected.toList)
    throw <| diagnostic .typeMismatch s!"wrong signature for {name}" []
      (some s!"Use call {typeName outputs} {name}({params})")
  let c : Call := ⟨op, name, results, args, metadata, conversion⟩
  checkArgs c
  return c

end LLVOS.LLO1.Intrinsic
