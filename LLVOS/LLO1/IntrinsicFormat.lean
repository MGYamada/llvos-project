module

public import LLVOS.SSA
public import LLVOS.ABI

public section
namespace LLVOS.LLO1.Intrinsic
open SSA (signBit mask)

inductive Rounding where
  | nearest | away | zero | up | down
  deriving Inhabited, DecidableEq

def roundingModes : List (String × Rounding) :=
  [("round.tonearest", .nearest), ("round.tonearestaway", .away),
   ("round.towardzero", .zero), ("round.upward", .up), ("round.downward", .down)]

inductive Special where
  | ieee       -- All-ones exponent encodes infinity and NaNs.
  | fn         -- Only the largest magnitude code is a NaN.
  | fnuz       -- The negative zero code encodes the only NaN.
  | finite     -- Every code is a finite number.
  | scale      -- Unsigned powers of two with a single NaN.
  deriving Inhabited, DecidableEq

structure Format where
  bits : Nat
  fraction : Nat
  bias : Nat
  special : Special
  deriving Inhabited

-- Names and layouts from LLVM 23's APFloat semantics. These are
-- encodings in integers, never new SSA or distributed element types.
def formats : List (String × Format) :=
  [("Float8E5M2", ⟨8, 2, 15, .ieee⟩), ("Float8E5M2FNUZ", ⟨8, 2, 16, .fnuz⟩),
   ("Float8E4M3", ⟨8, 3, 7, .ieee⟩), ("Float8E4M3FN", ⟨8, 3, 7, .fn⟩),
   ("Float8E4M3FNUZ", ⟨8, 3, 8, .fnuz⟩), ("Float8E4M3B11FNUZ", ⟨8, 3, 11, .fnuz⟩),
   ("Float8E3M4", ⟨8, 4, 3, .ieee⟩), ("Float8E8M0FNU", ⟨8, 0, 127, .scale⟩),
   ("Float6E3M2FN", ⟨6, 2, 3, .finite⟩), ("Float6E2M3FN", ⟨6, 3, 1, .finite⟩),
   ("Float4E2M1FN", ⟨4, 1, 1, .finite⟩)]

def binary32 : Format := ⟨32, 23, 127, .ieee⟩

def Format.largest (f : Format) : UInt64 :=
  match f.special with
  | .ieee => mask (f.bits-1) - (1 <<< f.fraction.toUInt64)
  | .fn => mask (f.bits-1) - 1
  | .scale => 254
  | .finite | .fnuz => mask (f.bits-1)

-- Evaluate the positive finite number at a magnitude code. Also handles
-- its hypothetical successor at the top of the range for correct rounding.
private def Format.positive (f : Format) (code : UInt64) : Float :=
  let e := code >>> f.fraction.toUInt64
  if e == 0 && f.special != .scale then
    code.toFloat.scaleB (1 - Int.ofNat f.bias - Int.ofNat f.fraction)
  else
    let bias := (1023 - f.bias).toUInt64 <<< 52
    Float.ofBits (bias + (code <<< (52-f.fraction).toUInt64))

def Format.unpack (f : Format) (x : UInt64) (t : ScalarType) : UInt64 := Id.run do
  let sign := f.special != .scale && x > mask (f.bits-1)
  let code := if sign then x - signBit f.bits else x
  let magnitude :=
    if f.special == .fnuz && x == signBit f.bits then Float.ofBits 0x7ff8000000000000
    else if code ≤ f.largest then f.positive code
    else if f.special == .ieee && code == f.largest + 1 then Float.ofBits 0x7ff0000000000000
    else Float.ofBits 0x7ff8000000000000
  let v := if sign then -magnitude else magnitude
  return if t == .f32 then encode32 v.toFloat32 else encode64 v

/-- Locate adjacent representable values without rounding the input. Their
midpoint is exact in double precision, even for subnormal binary32 values.
This reference does not depend on the CPU's packing instructions. -/
def Format.pack (f : Format) (r : Rounding) (sat : Bool) (t : ScalarType)
    (x : UInt64) : Except ABI.Fault UInt64 := do
  let negative := x &&& signBit (8*t.bytes) != 0
  let sign := if negative then signBit f.bits else 0
  let v := if t == .f32 then (Float32.ofBits x.toUInt32).toFloat else Float.ofBits x
  if v.isNaN then
    match f.special with
    | .ieee =>
      if f.bits == 32 then return 0x7fc00000
      let n := if t == .f32 then 23 else 52
      let payload := (x &&& mask n) >>> (n - f.fraction).toUInt64
      return sign ||| (f.largest + 1) ||| max 1 payload
    | .fn => return sign ||| (f.largest + 1)
    | .fnuz => return signBit f.bits
    | .scale => return 255
    | .finite => throw .intrinsic
  if f.special == .scale && v < 0.0 then
    if sat then return 0
    throw .intrinsic
  let mag := v.abs
  let mut base : UInt64 := 0
  for i in [:f.bits] do
    let candidate := base ||| signBit (f.bits-i)
    if candidate ≤ f.largest && f.positive candidate ≤ mag then base := candidate
  let low := f.positive base
  let high := f.positive (base+1)
  let mid := (low + high) * 0.5
  let up := match r with
    | .zero => false
    | .down => negative && mag > low
    | .up => !negative && mag > low
    | .away => decide (mag ≥ mid)
    | .nearest => mag > mid || (mag == mid && (f.fraction == 0 || base % 2 == 1))
  let mut code := if up || mag ≥ high then base + 1 else base
  if code > f.largest then
    -- fptrunc.round overflows toward a finite value in directed modes.
    let towardFinite := r == .zero || (r == .down && !negative) || (r == .up && negative)
    if sat || (f.bits == 32 && towardFinite && v.isFinite) then code := f.largest
    else if f.special != .ieee then throw .intrinsic
  if f.special == .scale || (f.special == .fnuz && code == 0) then return code
  return code ||| sign

end LLVOS.LLO1.Intrinsic
