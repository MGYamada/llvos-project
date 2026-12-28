module

public import LLVOS.SSA.Parse

public section

namespace LLVOS.SSA.Inline

/-! Read source attributes in canonical llvm-dis order. LLVOS regenerates
    code from numeric SSA. No source attribute enters the saved image. -/

/-- A zero-based, half-open return range. Clang prints large unsigned
    endpoints in signed decimal, e.g. -1 for the all-ones bit pattern. -/
structure ReturnLimit where
  function : String
  spelling : String
  upper : UInt64

def returnLimit? (name : String) (output : ScalarType) (ws : List String) :
    Except Diagnostic (Option ReturnLimit) := do
  let attrs := ws.dropWhile (fun w =>
    ["define", "internal", "private", "dso_local", "noundef", "hidden", "fastcc"].contains w)
  match attrs with
  | [] => return none
  | ["range", "(", "i64", "0", ",", hi, ")"] =>
    let upper ← Text.literal 64 hi
    unless output == .i64 && upper != 0 do
      throw <| diagnostic .invalidArgument s!"invalid return range(i64 0, {hi}) in {name}"
    return some ⟨name, hi, upper⟩
  | "range" :: _ =>
    throw <| diagnostic .invalidArgument s!"unsupported return range in {name}, expected range(i64 0, UPPER)"
  | w :: _ =>
    throw <| diagnostic .invalidArgument s!"unsupported linkage or return attribute {w} in {name}"

private def codegenOption (key value : String) : Bool :=
  match key with
  | "\"frame-pointer\"" =>
    ["\"none\"", "\"non-leaf\"", "\"non-leaf-no-reserve\"", "\"all\""].contains value
  | "\"no-trapping-math\"" => value == "\"true\""
  | "\"stack-protector-buffer-size\"" =>
    (decimalNat? ((value.drop 1).dropEnd 1).toString).any (· > 0)
  | "\"target-cpu\"" | "\"target-features\"" | "\"tune-cpu\"" =>
    value.startsWith "\"" && value.endsWith "\""
  | _ => false

/-- Preserve the first attribute that requires the integer-only check.
    Match attributes together with their arguments, never as loose tokens. -/
def functionAttributes (name : String) (ws : List String) (restricted : Option String := none) :
    Except Diagnostic (Option String) := do
  let unsupported := fun w => diagnostic .invalidArgument s!"unsupported function attribute {w} in {name}"
  match ws with
  | [] => return restricted
  | "memory" :: "(" :: "none" :: ")" :: rest =>
    functionAttributes name rest restricted
  | "uwtable" :: "(" :: mode :: ")" :: rest =>
    unless mode == "sync" || mode == "async" do throw <| unsupported "uwtable"
    functionAttributes name rest restricted
  | key :: "=" :: value :: rest =>
    unless codegenOption key value do throw <| unsupported s!"{key}={value}"
    functionAttributes name rest (restricted <|> some s!"{key} in {name}")
  | "ssp" :: rest =>
    functionAttributes name rest (restricted <|> some s!"ssp in {name}")
  | w :: rest =>
    unless ["{", "}", "local_unnamed_addr", "unnamed_addr", "nounwind", "noinline", "alwaysinline",
        "inlinehint", "willreturn", "mustprogress", "norecurse", "nofree", "nosync", "speculatable",
        "optnone", "optsize", "minsize", "cold", "hot", "uwtable"].contains w || w.startsWith "!" do
      throw <| unsupported w
    functionAttributes name rest restricted

/-- Inclusive bound on a definition, independent of its operands.
    SSA validation checks that the shift count is below 64. -/
def returnBound? : Expr → Option UInt64
  | .binary .shl 64 _ (.lit n) => some ((-1 : UInt64) <<< n)
  | _ => none

/-- Every bit set by a left shift is also set when shifting the all-ones
    word by the same count. Any new rule in returnBound? needs a proof. -/
theorem returnBound_sound (e : Expr) (regs : Array UInt64) (bound : UInt64)
    (h : returnBound? e = some bound) : e.eval regs ≤ bound := by
  unfold returnBound? at h
  split at h
  · rename_i x n
    cases h
    have hm : mask 64 = -1 := by decide
    simpa only [Expr.eval, Value.read, Binary.eval, hm, UInt64.and_neg_one,
      UInt64.neg_one_shiftLeft_and_shiftLeft] using
      (UInt64.and_le_left (a := (-1 : UInt64) <<< n) (b := x.read regs <<< n))
  · contradiction

/-- Each return operand is recorded before a helper's ret becomes a jump.
    After validation a register has a unique definition dominating its use.
    Unknown bounds, including arbitrary parameters and phis, never suffice. -/
def checkReturns (returns : Array (ReturnLimit × String)) (regs : Text.Names) (g : Graph) :
    Except Diagnostic Unit := do
  if returns.isEmpty then return
  let mut bounds : Std.HashMap Nat UInt64 := {}
  for b in g do
    for (dst, e) in b.body do
      if let some hi := returnBound? e then bounds := bounds.insert dst hi
  for (limit, operand) in returns do
    let bound := match ← Text.value regs 64 operand with
      | .lit x => some x
      | .reg id => bounds[id]?
    unless bound.any (· < limit.upper) do
      let detail := match bound with
        | some hi => s!"the upper bound {hi} is not less than {limit.upper}"
        | none => "expected a literal or the direct result of an unflagged constant left shift"
      throw <| diagnostic .invalidArgument
        s!"cannot prove return range(i64 0, {limit.spelling}) in {limit.function} on every return path: {detail}"

end LLVOS.SSA.Inline
