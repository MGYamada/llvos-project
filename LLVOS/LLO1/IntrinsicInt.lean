module

public import LLVOS.LLO1.Intrinsic

public section
namespace LLVOS.LLO1.Intrinsic
open SSA (mask signBit signedKey)
open ABI (Fault)

private def rearrange (op : Op) (bits : Nat) (x y : UInt64) : UInt64 := Id.run do
  let mut out : UInt64 := 0
  let mut cursor : UInt64 := 0
  for i in [:bits] do
    let bit := (1 : UInt64) <<< i.toUInt64
    let packed := (1 : UInt64) <<< cursor
    match op with
    | .bitreverse => out := (out <<< 1) ||| ((x &&& bit) >>> i.toUInt64)
    | .bswap =>
      if i % 8 == 0 then out := (out <<< 8) ||| ((x >>> i.toUInt64) &&& 255)
    | .ctpop => if x &&& bit != 0 then out := out + 1
    | .clmul => if y &&& bit != 0 then out := out ^^^ (x <<< i.toUInt64)
    | .pext | .pdep =>
      if y &&& bit != 0 then
        let (src, dst) := if op == .pext then (bit, packed) else (packed, bit)
        if x &&& src != 0 then out := out ||| dst
        cursor := cursor + 1
    | _ => unreachable!
  return out &&& mask bits

private def checkedMath (op : Op) (b : Nat) (x y : UInt64) : Except Fault (UInt64 × UInt64) := do
  let isSigned := [.saddSat, .ssubSat, .sshlSat, .saddOverflow, .ssubOverflow,
    .smulOverflow].contains op
  let decode := fun (v : UInt64) => if isSigned then signed b v else Int.ofNat v.toNat
  let a := decode x
  let d := decode y
  let raw ← match op with
    | .saddSat | .uaddSat | .saddOverflow | .uaddOverflow => pure (a + d)
    | .ssubSat | .usubSat | .ssubOverflow | .usubOverflow => pure (a - d)
    | .smulOverflow | .umulOverflow => pure (a * d)
    | .sshlSat | .ushlSat => do
      if y.toNat ≥ b then throw Fault.shift
      pure (a * 2^y.toNat)
    | _ => unreachable!
  let bounded := clamp isSigned b raw
  if [.saddOverflow, .uaddOverflow, .ssubOverflow, .usubOverflow, .smulOverflow, .umulOverflow].contains op then
    return (word b raw, (raw != bounded).toUInt64)
  return (word b bounded, 0)

/-- Inputs are already truncated to the operand width. The result of a
three-way comparison may have a different width from its operands. -/
def evalInt (op : Op) (b resultBits : Nat) (x y z : UInt64) : Except Fault (UInt64 × UInt64) := do
  if y == 1 && op.forbidden? b == some x then throw .intrinsic
  let sx := signedKey b x
  let sy := signedKey b y
  let value ← match op with
    | .abs => pure (if x < signBit b then x else (0-x) &&& mask b)
    | .smin => pure (if sx < sy then x else y)
    | .smax => pure (if sx > sy then x else y)
    | .umin => pure (min x y)
    | .umax => pure (max x y)
    | .ucmp | .scmp =>
      let lt := if op == .ucmp then x < y else sx < sy
      pure (if x == y then 0 else if lt then mask resultBits else 1)
    | .bswap | .bitreverse | .ctpop | .pext | .pdep | .clmul => pure (rearrange op b x y)
    | .ctlz => pure (if x == 0 then b.toUInt64 else (b - 1 - x.toNat.log2).toUInt64)
    | .cttz => pure (if x == 0 then b.toUInt64 else (x &&& (0 - x)).toNat.log2.toUInt64)
    | .fshl | .fshr =>
      let count := z.toNat % b
      -- Nat shifts also handle a complementary shift of exactly 64.
      let n := if op == .fshl then b - count else count
      pure (((x.toNat <<< b ||| y.toNat) >>> n).toUInt64 &&& mask b)
    | .expect | .probability | .copy => pure x
    | _ =>
      if op.fixed then op.fixedValue b x y z.toNat
      else return ← checkedMath op b x y
  return (value, 0)

end LLVOS.LLO1.Intrinsic
