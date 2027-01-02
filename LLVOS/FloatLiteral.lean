module

public import LLVOS.Floating
public import LLVOS.Diagnostic

/-- External decimal fields consist of ASCII digits with no separators. -/
public def LLVOS.decimalNat? (s : String) : Option Nat :=
  if s.isEmpty || !s.all Char.isDigit then none else s.toNat?

namespace LLVOS.Parser

private def sign (s : String) : Bool × String :=
  if s.startsWith "-" || s.startsWith "+" then (s.startsWith "-", (s.drop 1).toString)
  else (false, s)

private def decimal? (s : String) : Option (Nat × Int) := do
  let (mantissa, exponent) ← match s.splitToList (fun c => c == 'e' || c == 'E') with
    | [m] => some (m, (0 : Int))
    | [m, e] => do
      let (negative, digits) := sign e
      let n := Int.ofNat (← decimalNat? digits)
      pure (m, if negative then -n else n)
    | _ => none
  match mantissa.splitOn "." with
  | [whole] => return (← decimalNat? whole, exponent)
  | [whole, frac] => return (← decimalNat? (whole ++ frac), exponent - frac.length)
  | _ => none

private def hexBits? (s : String) (width : Nat) : Option UInt64 := do
  guard (s.length == width)
  let mut bits := 0
  for c in s.toList do
    let digit ← if c.isDigit then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
      else none
    bits := bits * 16 + digit.toUInt64
  return bits

/-- Round the exact decimal once in the destination format, including
    subnormals. Raw bits bypass the model to preserve every NaN payload. -/
public def floatLiteral (ty : ScalarType) (s : String) : Except Diagnostic UInt64 := do
  unless ty.isFloat do
    throw <| diagnostic .typeMismatch s!"expected a floating type, got {ty}" [] (some "Use f32 or f64")
  let single := ty == .f32
  let width := 2 * ty.bytes
  let hint := some s!"Use a decimal such as -1.5e2 or 'f0x' followed by {width} hexadecimal digits"
  if s.startsWith "f0x" then
    let some bits := hexBits? (s.drop 3).toString width |
      throw <| diagnostic .invalidNumber s!"invalid {ty} bit literal '{s}'" [] hint
    return bits
  let (negative, magnitude) := sign s
  let some (m, e) := decimal? magnitude |
    throw <| diagnostic .invalidNumber s!"invalid {ty} literal '{s}'" [] hint
  let bits := if single then (Float32.Model.ofScientific m e).toBits.toUInt64
    else (Float.Model.ofScientific m e).toBits
  let inf := if single then Float32.Model.inf.toBits.toUInt64 else Float.Model.inf.toBits
  if m != 0 && (bits == 0 || bits == inf) then
    let result := if bits == 0 then "zero" else "infinity"
    throw <| diagnostic .invalidNumber s!"{ty} literal '{s}' rounds to {result}" []
      (some s!"Use a representable {ty} value or specify the intended bits with 'f0x' and {width} hexadecimal digits")
  return if negative then bits ||| (if single then 0x80000000 else 0x8000000000000000) else bits

/-- LLVM 23 prints infinities and NaNs symbolically. The printed payload
    excludes the quiet bit. Decode the original word without a host float. -/
public def llvmFloatLiteral (ty : ScalarType) (s : String) : Except Diagnostic UInt64 := do
  let (neg, magnitude) := sign s
  let inf : UInt64 := if ty == .f32 then 0x7f800000 else 0x7ff0000000000000
  let q : UInt64 := if ty == .f32 then 0x400000 else 0x8000000000000
  let signBit : UInt64 := if ty == .f32 then 0x80000000 else 0x8000000000000000
  let base := if neg then inf ||| signBit else inf
  if magnitude == "inf" then return base
  if magnitude == "qnan" then return base ||| q
  if magnitude.startsWith "nan(0x" || magnitude.startsWith "snan(0x" then
    let signaling := magnitude.startsWith "s"
    let digits := ((magnitude.drop (if signaling then 7 else 6)).dropEnd 1).toString
    let some payload := hexBits? digits digits.length |
      throw <| diagnostic .invalidNumber "invalid LLVM NaN payload"
    unless magnitude.endsWith ")" && digits.length ≤ 13 && payload < q && payload != 0 do
      throw <| diagnostic .invalidNumber "invalid LLVM NaN payload"
    return base ||| payload ||| (if signaling then 0 else q)
  floatLiteral ty s

end LLVOS.Parser
