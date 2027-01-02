module

public import LLVOS.LLO1.IntrinsicInt

public section
namespace LLVOS.LLO1.Intrinsic
open SSA (Ty Value signBit)
open ABI (Fault)

/-- Classify the original bits. Converting to Float first could quiet an sNaN. -/
private def fpClass (t : ScalarType) (x : UInt64) : UInt64 :=
  let negative := x &&& signBit (8*t.bytes) != 0
  let fraction := if t == .f32 then 23 else 52
  let exponent := if t == .f32 then 8 else 11
  let e := (x >>> fraction.toUInt64) &&& SSA.mask exponent
  let m := x &&& SSA.mask fraction
  if e == SSA.mask exponent then
    if m == 0 then (if negative then 4 else 512)
    else if m < signBit fraction then 1 else 2
  else if e != 0 then (if negative then 8 else 256)
  else if m != 0 then (if negative then 16 else 128)
  else if negative then 32 else 64

-- The input is already a Float32 or Float. A rounded integral result is
-- exactly representable at that same precision. Keep the sign of zero.
private def even (x : Float) : Float := Id.run do
  if x.abs ≥ 4503599627370496.0 || !x.isFinite then return x
  let low := x.abs.floor
  let frac := x.abs - low
  let up := frac > 0.5 || (frac == 0.5 && low.toUInt64 % 2 == 1)
  let y := if up then low + 1.0 else low
  return if x.toBits >>> 63 == 1 then -y else y

private def trunc (x : Float) : Float :=
  if x < 0.0 then x.ceil else x.floor

private def powi (t : ScalarType) (x : UInt64) (exponent : Int) : UInt64 := Id.run do
  let one := if t == .f32 then encode32 1.0 else encode64 1.0
  let mut acc := one
  let mut power := x
  let mut n := exponent.natAbs
  for _ in [:64] do
    if n == 0 then break
    if n % 2 == 1 then acc := FPOp.mul.eval t acc power
    n := n / 2
    power := FPOp.mul.eval t power power
  return if exponent < 0 then FPOp.div.eval t one acc else acc

/-- Reduce before multiplying by pi. Even huge integral arguments and
half-integers have exact zeros. Mirror this reduction in the CPU lowering. -/
private def sincospi (x : Float) : Float × Float := Id.run do
  let n := even x
  let r := x - n
  let odd := n.abs < 9007199254740992.0 && n.abs.toUInt64 % 2 == 1
  let swap := r.abs > 0.25
  let a := (if swap then 0.5 - r.abs else r.abs) * 3.141592653589793
  let (s, c) := if swap then (a.cos, a.sin) else (a.sin, a.cos)
  let negSin := if r == 0.0 then x.toBits >>> 63 == 1 else decide (r < 0.0) != odd
  return (if negSin then -s else s, if odd && c != 0.0 then -c else c)

private def floatResult (op : Op) (t : ScalarType) (x y z : UInt64) : UInt64 :=
  let unary := fun (f : Float32 → Float32) (g : Float → Float) =>
    if t == .f32 then encode32 (f (Float32.ofBits x.toUInt32)) else encode64 (g (Float.ofBits x))
  let binary := fun (f : Float32 → Float32 → Float32) (g : Float → Float → Float) =>
    if t == .f32 then encode32 (f (Float32.ofBits x.toUInt32) (Float32.ofBits y.toUInt32))
    else encode64 (g (Float.ofBits x) (Float.ofBits y))
  let sign := signBit (8*t.bytes)
  match op with
  | .sqrt => sqrtWord t x
  | .sin => unary Float32.sin Float.sin
  | .cos => unary Float32.cos Float.cos
  | .tan => unary Float32.tan Float.tan
  | .asin => unary Float32.asin Float.asin
  | .acos => unary Float32.acos Float.acos
  | .atan => unary Float32.atan Float.atan
  | .atan2 => binary Float32.atan2 Float.atan2
  | .sinh => unary Float32.sinh Float.sinh
  | .cosh => unary Float32.cosh Float.cosh
  | .tanh => unary Float32.tanh Float.tanh
  | .exp => unary Float32.exp Float.exp
  | .exp2 => unary Float32.exp2 Float.exp2
  | .exp10 => unary (Float32.pow 10.0) (Float.pow 10.0)
  | .log => unary Float32.log Float.log
  | .log2 => unary Float32.log2 Float.log2
  | .log10 => unary Float32.log10 Float.log10
  | .pow => binary Float32.pow Float.pow
  | .fma | .fmuladd =>
    if t == .f32 then encode32 (Float32.fma (Float32.ofBits x.toUInt32)
      (Float32.ofBits y.toUInt32) (Float32.ofBits z.toUInt32))
    else encode64 (Float.fma (Float.ofBits x) (Float.ofBits y) (Float.ofBits z))
  | .fabs => x &&& (sign - 1)
  | .copysign => (x &&& (sign - 1)) ||| (y &&& sign)
  | .floor => unary Float32.floor Float.floor
  | .ceil => unary Float32.ceil Float.ceil
  | .round => unary Float32.round Float.round
  | .trunc => unary (fun v => (trunc v.toFloat).toFloat32) trunc
  | .rint | .nearbyint | .roundeven => unary (fun v => (even v.toFloat).toFloat32) even
  | .minimum => binary Float32.minimum Float.minimum
  | .maximum => binary Float32.maximum Float.maximum
  | .minnum | .minimumnum => binary Float32.minimumNumber Float.minimumNumber
  | .maxnum | .maximumnum => binary Float32.maximumNumber Float.maximumNumber
  | .canonicalize => unary id id
  | .fence | .copy => x
  | .isFPClass => (fpClass t x &&& y != 0).toUInt64
  | _ => unreachable!

private def width (t : Ty) : Nat := match t with
  | .int b => b
  | .fp f => f.bytes * 8

private def evalFloat (c : Call) (t : ScalarType) (x y z : UInt64) : UInt64 × UInt64 := Id.run do
  let asDouble := fun _ : Unit =>
    if t == .f32 then (Float32.ofBits x.toUInt32).toFloat else Float.ofBits x
  let encode := fun v : Float => if t == .f32 then encode32 v.toFloat32 else encode64 v
  match c.op with
  | .sincos => return (floatResult .sin t x 0 0, floatResult .cos t x 0 0)
  | .sincospi =>
    let (s, co) := sincospi (asDouble ())
    return (encode s, encode co)
  | .modf =>
    let v := asDouble ()
    let i := trunc v
    let f := if v.isInf || v == i then Float.ofBits (v.toBits &&& signBit 64) else v - i
    return (encode f, encode i)
  | .frexp =>
    let v := asDouble ()
    if !v.isFinite then return (encode v, 0)
    let (f, e) := v.frExp
    return (encode f, word (width c.results[1]!) e)
  | .powi | .ldexp =>
    let e := signed (width c.args[1]!.1) y
    if c.op == .powi then return (powi t x e, 0)
    let exponent := max (-4096) (min 4096 e)
    if t == .f32 then return (encode32 ((Float32.ofBits x.toUInt32).scaleB exponent), 0)
    return (encode64 ((Float.ofBits x).scaleB exponent), 0)
  | .fptosiSat | .fptouiSat | .lround | .llround | .lrint | .llrint =>
    let v := asDouble ()
    let rounded := match c.op with
      | .lrint | .llrint => even v
      | .lround | .llround => v.round
      | _ => v
    let b := width c.results[0]!
    if c.op == .fptouiSat then return (min (SSA.mask b) rounded.toUInt64, 0)
    return (word b (clamp true b rounded.toInt64.toInt), 0)
  | _ => return (floatResult c.op t x y z, 0)

def Call.run (c : Call) (dst : Nat) (regs : Array UInt64) : Except Fault (Array UInt64) := do
  let read := fun (i : Nat) => match c.args[i]? with
    | some (_, arg) => arg.read regs
    | none => 0
  let (a, b) ← match c.conversion, c.args[0]!.1 with
    | .none, .int n => evalInt c.op n (width c.results[0]!) (read 0) (read 1) (read 2)
    | .none, .fp t => pure (evalFloat c t (read 0) (read 1) (read 2))
    | .truncate r, .fp t => do pure (← binary32.pack r false t (read 0), 0)
    | .pack f r, .fp t => do pure (← f.pack r (read 1 == 1) t (read 0), 0)
    | .unpack f, .int _ => do
      let .fp t := c.results[0]! | unreachable!
      pure (f.unpack (read 0) t, 0)
    | _, _ => unreachable!
  let output := regs.set! dst a
  return if c.results.size == 2 then output.set! (dst+1) b else output

end LLVOS.LLO1.Intrinsic
