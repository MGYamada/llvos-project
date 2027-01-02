module

public import LLVOS.LLO1.Program
import Std.Data.HashSet.Basic

public section
namespace LLVOS.LLO1.IR
open SSA (Ty Value)
open ABI (Fault)

def guardIR (name ok code : String) : String :=
  s!"  br i1 {ok}, label %pass.{name}, label %fail.{name}\nfail.{name}:\n" ++
  s!"  ret i32 {code}\npass.{name}:\n"

namespace Builtin
open Intrinsic (Call Op typeName withMetadata Format Rounding)

/-- Bit operations and copies must see *normalized* arithmetic inputs, but
must not quiet or canonicalize a NaN supplied directly by the caller. -/
def bitwise : Op → Bool
  | .fabs | .copysign | .isFPClass | .copy | .fence => true
  | _ => false

-- Rank specialization can turn even a parameter into a constant. LLVM's
-- constant folder and the host's math library may round differently.
-- Keep these operations on the same runtime path as dynamic operands.
private def runtimeMath : Op → Bool
  | .sin | .cos | .tan | .asin | .acos | .atan | .atan2 | .sinh | .cosh | .tanh
  | .exp | .exp2 | .exp10 | .log | .log2 | .log10 | .pow | .sincos | .sincospi => true
  | _ => false

private def decl (result name : String) (params : List String) : String :=
  s!"declare {result} {name}({String.intercalate ", " params})\n"

-- A backend can combine sin(x) and cos(x) into a single libcall even
-- without fast-math. On Darwin its last bit can differ from the two
-- scalar calls made by Lean. Keep cos in a separate tail-call wrapper.
private def cosine (t fp : String) : List String :=
  [decl t s!"@llvm.cos.{fp}" [t],
   s!"define internal {t} @llvos.cos.{fp}({t} %x) noinline \"llvos.compute\" " ++ "{\n" ++
   s!"  %r = tail call {t} @llvm.cos.{fp}({t} %x)\n  ret {t} %r\n" ++ "}\n"]

-- llvm.powi only has portable runtime support for a C int exponent.
-- Implement exponentiation by squaring for all LLO integer widths. A
-- negative exponent is inverted once and INT_MIN works as unsigned bits.
private def power (t : String) : String :=
  s!"define internal {t} @llvos.powi.{t}({t} %x, i64 %e) \"llvos.compute\" " ++ "{\n" ++
  "start:\n  %neg = icmp slt i64 %e, 0\n  %inv = sub i64 0, %e\n" ++
  "  %mag = select i1 %neg, i64 %inv, i64 %e\n  br label %loop\nloop:\n" ++
  "  %n = phi i64 [ %mag, %start ], [ %next, %body ]\n" ++
  s!"  %a = phi {t} [ 1.0, %start ], [ %updated, %body ]\n" ++
  s!"  %p = phi {t} [ %x, %start ], [ %square, %body ]\n" ++
  "  %done = icmp eq i64 %n, 0\n  br i1 %done, label %end, label %body\nbody:\n" ++
  s!"  %bit = trunc i64 %n to i1\n  %product = fmul {t} %a, %p\n" ++
  s!"  %updated = select i1 %bit, {t} %product, {t} %a\n  %square = fmul {t} %p, %p\n" ++
  s!"  %next = lshr i64 %n, 1\n  br label %loop\nend:\n  %recip = fdiv {t} 1.0, %a\n" ++
  s!"  %v = select i1 %neg, {t} %recip, {t} %a\n  ret {t} %v\n" ++ "}\n"

-- The CPU targets do not share a sincospi libcall. Reduce to the closest
-- quarter cycle in double precision, then use ordinary LLVM sin and cos.
private def sincospi : String :=
  "define internal { double, double } @llvos.sincospi(double %x) \"llvos.compute\" {
  %n = call double @llvm.roundeven.f64(double %x)
  %r = fsub double %x, %n
  %an = call double @llvm.fabs.f64(double %n)
  %ar = call double @llvm.fabs.f64(double %r)
  %oddRange = fcmp olt double %an, 9007199254740992.0
  %nInt = call i64 @llvm.fptoui.sat.i64.f64(double %an)
  %oddBit = trunc i64 %nInt to i1
  %odd = and i1 %oddRange, %oddBit
  %swap = fcmp ogt double %ar, 0.25
  %other = fsub double 0.5, %ar
  %m = select i1 %swap, double %other, double %ar
  %angle = fmul double %m, 3.141592653589793
  %s0 = call double @llvm.sin.f64(double %angle)
  %c0 = call double @llvos.cos.f64(double %angle)
  %s = select i1 %swap, double %c0, double %s0
  %c = select i1 %swap, double %s0, double %c0
  %xBits = bitcast double %x to i64
  %negative = icmp slt i64 %xBits, 0
  %zero = fcmp oeq double %r, 0.0
  %below = fcmp olt double %r, 0.0
  %flip = xor i1 %odd, %below
  %negSin = select i1 %zero, i1 %negative, i1 %flip
  %nonzero = fcmp une double %c, 0.0
  %negCos = and i1 %odd, %nonzero
  %ns = fneg double %s
  %nc = fneg double %c
  %sr = select i1 %negSin, double %ns, double %s
  %cr = select i1 %negCos, double %nc, double %c
  %first = insertvalue { double, double } poison, double %sr, 0
  %pair = insertvalue { double, double } %first, double %cr, 1
  ret { double, double } %pair
}
"

private def deps (fn : Call) (native : Bool) : List String := Id.run do
  let ret := typeName fn.results
  let args := fn.args.toList.map (toString ∘ Prod.fst)
  let direct := [decl ret fn.name (withMetadata fn.metadata args true)]
  if !native then return direct
  let src := args.headD ""
  let fp := if src == "float" then "f32" else "f64"
  match fn.op with
  | .cos => return cosine src fp
  | .sincos => return decl src s!"@llvm.sin.{fp}" [src] :: cosine src fp
  | .sincospi =>
    return cosine "double" "f64" ++ [decl "i64" "@llvm.fptoui.sat.i64.f64" ["double"], sincospi] ++
      ["roundeven", "fabs", "sin"].map fun n => decl "double" s!"@llvm.{n}.f64" ["double"]
  | .copy | .fptruncRound | .pack | .unpack => return []
  | .powi => return [power src]
  | .ldexp => return [decl src s!"@llvm.ldexp.{fp}.i32" [src, "i32"]]
  | .frexp => return [decl ("{ " ++ src ++ ", i32 }") s!"@llvm.frexp.{fp}.i32" [src],
                       decl "i1" s!"@llvm.is.fpclass.{fp}" [src, "i32"]]
  | .fmuladd => return [decl src s!"@llvm.fma.{fp}" args]
  | .minnum => return [decl src s!"@llvm.minimumnum.{fp}" args]
  | .maxnum => return [decl src s!"@llvm.maximumnum.{fp}" args]
  | .exp10 => return [decl src s!"@llvm.pow.{fp}" [src, src]]
  | .lround | .llround | .lrint | .llrint =>
    let mode := if fn.op == .lround || fn.op == .llround then "round" else "roundeven"
    return [decl src s!"@llvm.{mode}.{fp}" [src], decl ret s!"@llvm.fptosi.sat.{ret}.{fp}" [src]]
  | _ => return if fn.op.fixed then [] else direct

def declarations (p : Program) (native : Bool) : String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out := ""
  for f in p.functions ++ p.kernels ++ #[p.entry] do
    for b in f.blocks do
      for a in b.body do
        if let .intrinsic _ fn := a then
          let mut lines := deps fn native
          if native && runtimeMath fn.op then
            let .fp t := fn.args[0]!.1 | unreachable!
            lines := decl t.llvm s!"@llvm.arithmetic.fence.{t}" [t.llvm] :: lines
          for line in lines do
            if !seen.contains line then
              seen := seen.insert line
              out := out ++ line
  return out

private structure Code where
  dst : Nat
  next : Nat := 0
  text : String := ""

private abbrev Build := StateM Code

private def append (ir : String) : Build Unit :=
  modify fun s => {s with text := s.text ++ ir}

private def tmp (rhs : String) : Build String := do
  let s ← get
  let name := s!"%intr.{s.dst}.{s.next}"
  set {s with next := s.next + 1, text := s.text ++ s!"  {name} = {rhs}\n"}
  return name

private def require (test : String) (fault : Fault) : Build Unit := do
  let ok ← tmp test
  let s ← get
  append (guardIR s!"intr.{s.dst}.{s.next}" ok (toString fault.code))

private def integerCast (value : String) (src dst : Nat) : Build String := do
  if src == dst then return value
  let op := if src > dst then "trunc" else "sext"
  tmp s!"{op} i{src} {value} to i{dst}"

/-- Widen before scaling. With the checked scale, 2*b bits suffice even for
a signed minimum divided by -1. The final narrowing is always guarded or
saturating. This also fixes a rounding direction for fractional results. -/
private def fixed (op : Op) (b : Nat) (x y : String) (scale : UInt64) : Build String := do
  let signed := op.signedFixed
  let ext := if signed then "sext" else "zext"
  let wide := s!"i{2*b}"
  let t := s!"i{b}"
  let a ← tmp s!"{ext} {t} {x} to {wide}"
  let d ← tmp s!"{ext} {t} {y} to {wide}"
  let div := if signed then "sdiv" else "udiv"
  let raw ← if op.divFixed then do
      require s!"icmp ne {t} {y}, 0" .division
      let num ← tmp s!"shl {wide} {a}, {scale}"
      tmp s!"{div} {wide} {num}, {d}"
    else do
      let prod ← tmp s!"mul {wide} {a}, {d}"
      tmp s!"{div} {wide} {prod}, {(2^scale.toNat : Nat)}"
  if !op.saturatingFixed then
    let small ← tmp s!"trunc {wide} {raw} to {t}"
    let back ← tmp s!"{ext} {t} {small} to {wide}"
    require s!"icmp eq {wide} {raw}, {back}" .intrinsic
    return s!"trunc {wide} {raw} to {t}"
  let limit : Nat := 2^(if signed then b-1 else b)
  let gt := if signed then "sgt" else "ugt"
  let high ← tmp s!"icmp {gt} {wide} {raw}, {limit-1}"
  let capped ← tmp s!"select i1 {high}, {wide} {limit-1}, {wide} {raw}"
  let mut value := capped
  if signed then
    let low ← tmp s!"icmp slt {wide} {raw}, -{limit}"
    value ← tmp s!"select i1 {low}, {wide} -{limit}, {wide} {capped}"
  return s!"trunc {wide} {value} to {t}"

-- Fold IEEE bits to a magnitude and a discarded remainder. Always widen
-- float to double first so even the smallest input fits a normal mantissa
-- or lies strictly below the rounding midpoint. Limit shifts to 54.
private def quantize (f : Format) (mode : Rounding) (mag neg : String) : Build String := do
  let bias := (1023 - f.bias).toUInt64 <<< 52
  let drop := 52 - f.fraction
  let normal ← tmp s!"sub i64 {mag}, {bias}"
  let mut bits := normal
  let mut shift := toString drop
  if f.special == .scale then
    let tiny ← tmp s!"icmp ult i64 {mag}, {bias}"
    bits ← tmp s!"select i1 {tiny}, i64 0, i64 {normal}"
  else
    let e ← tmp s!"lshr i64 {mag}, 52"
    let sub ← tmp s!"icmp ule i64 {e}, {1023 - f.bias}"
    let n ← tmp s!"sub i64 {drop + 1024 - f.bias}, {e}"
    let tiny ← tmp s!"icmp ugt i64 {n}, 54"
    let cap ← tmp s!"select i1 {tiny}, i64 54, i64 {n}"
    shift ← tmp s!"select i1 {sub}, i64 {cap}, i64 {drop}"
    let fraction ← tmp s!"and i64 {mag}, {SSA.mask 52}"
    let hidden ← tmp s!"or i64 {fraction}, {SSA.signBit 53}"
    let denorm ← tmp s!"icmp eq i64 {e}, 0"
    let m ← tmp s!"select i1 {denorm}, i64 {fraction}, i64 {hidden}"
    bits ← tmp s!"select i1 {sub}, i64 {m}, i64 {normal}"
  let base ← tmp s!"lshr i64 {bits}, {shift}"
  if mode == .zero then return base
  let unit ← tmp s!"shl i64 1, {shift}"
  let mask ← tmp s!"sub i64 {unit}, 1"
  let rem ← tmp s!"and i64 {bits}, {mask}"
  let up ← match mode with
    | .up | .down => do
      let inexact ← tmp s!"icmp ne i64 {rem}, 0"
      let direction ← if mode == .down then pure neg else tmp s!"xor i1 {neg}, true"
      tmp s!"and i1 {inexact}, {direction}"
    | _ => do
      let half ← tmp s!"lshr i64 {unit}, 1"
      if mode == .away || f.fraction == 0 then tmp s!"icmp uge i64 {rem}, {half}"
      else
        let more ← tmp s!"icmp ugt i64 {rem}, {half}"
        let tie ← tmp s!"icmp eq i64 {rem}, {half}"
        let odd ← tmp s!"trunc i64 {base} to i1"
        let adjust ← tmp s!"and i1 {tie}, {odd}"
        tmp s!"or i1 {more}, {adjust}"
  let increment ← tmp s!"zext i1 {up} to i64"
  tmp s!"add i64 {base}, {increment}"

private def pack (f : Format) (mode : Rounding) (sat : Bool) (src : Ty) (x : String) :
    Build String := do
  if f.bits == 32 && mode == .nearest then return s!"fptrunc double {x} to float"
  let single := src == .fp .f32
  let d ← if single then tmp s!"fpext float {x} to double" else pure x
  let w ← tmp s!"bitcast double {d} to i64"
  let neg ← tmp s!"icmp slt i64 {w}, 0"
  let mag ← tmp s!"and i64 {w}, {SSA.mask 63}"
  let nan ← tmp s!"icmp ugt i64 {mag}, {(0x7ff0000000000000 : Nat)}"
  let raw ← quantize f mode mag neg
  let overflow ← tmp s!"icmp ugt i64 {raw}, {f.largest}"
  let mut cap := toString f.largest
  if f.special == .ieee && !sat then
    cap := toString (f.largest+1)
    if f.bits == 32 && mode != .away then
      let finite ← tmp s!"icmp ult i64 {mag}, {(0x7ff0000000000000 : Nat)}"
      let directed ← match mode with
        | .up => pure neg
        | .down => tmp s!"xor i1 {neg}, true"
        | _ => pure "true"
      let towardFinite ← tmp s!"and i1 {finite}, {directed}"
      cap ← tmp s!"select i1 {towardFinite}, i64 {f.largest}, i64 {cap}"
  else if !sat then
    let fits ← tmp s!"xor i1 {overflow}, true"
    require s!"or i1 {fits}, {nan}" .intrinsic
  let mut code ← tmp s!"select i1 {overflow}, i64 {cap}, i64 {raw}"
  let sign ← tmp s!"select i1 {neg}, i64 {SSA.signBit f.bits}, i64 0"
  if f.special == .scale then
    if !sat then require s!"fcmp uge double {d}, 0.0" .intrinsic
    code ← tmp s!"select i1 {neg}, i64 0, i64 {code}"
  else
    let signed ← tmp s!"or i64 {code}, {sign}"
    if f.special == .fnuz then
      let zero ← tmp s!"icmp eq i64 {code}, 0"
      code ← tmp s!"select i1 {zero}, i64 0, i64 {signed}"
    else code := signed
  let special ← match f.special with
    | .finite => do
      require s!"xor i1 {nan}, true" .intrinsic
      pure "0"
    | .scale => pure "255"
    | .fnuz => pure (toString (SSA.signBit f.bits))
    | .fn => tmp s!"or i64 {sign}, {f.largest+1}"
    | .ieee => do
      if f.bits == 32 then pure (toString (0x7fc00000 : Nat))
      else
        -- Preserve signaling vs quiet from the original argument. Widening
        -- a signaling float to double may already have quieted its NaN.
        let n := if single then 23 else 52
        let original ← if single then do
            let v ← tmp s!"bitcast float {x} to i32"
            tmp s!"zext i32 {v} to i64"
          else pure mag
        let frac ← tmp s!"and i64 {original}, {SSA.mask n}"
        let payload ← tmp s!"lshr i64 {frac}, {n-f.fraction}"
        let empty ← tmp s!"icmp eq i64 {payload}, 0"
        let nonzero ← tmp s!"select i1 {empty}, i64 1, i64 {payload}"
        let inf ← tmp s!"or i64 {sign}, {f.largest+1}"
        tmp s!"or i64 {inf}, {nonzero}"
  let result ← tmp s!"select i1 {nan}, i64 {special}, i64 {code}"
  if f.bits != 32 then return s!"trunc i64 {result} to i{f.bits}"
  let value ← tmp s!"trunc i64 {result} to i32"
  return s!"bitcast i32 {value} to float"

-- Construct a normal binary64 result by rebiasing the exponent. All
-- subnormal codes are exact multiples of one power of two.
private def unpack (f : Format) (dst x : String) : Build String := do
  let w ← tmp s!"zext i{f.bits} {x} to i64"
  let mag ← if f.special == .scale then pure w else tmp s!"and i64 {w}, {SSA.mask (f.bits-1)}"
  let expanded ← tmp s!"shl i64 {mag}, {52-f.fraction}"
  let normal ← tmp s!"add i64 {expanded}, {(1023 - f.bias).toUInt64 <<< 52}"
  let mut bits := normal
  if f.special != .scale then
    let sub ← tmp s!"icmp ult i64 {mag}, {SSA.signBit (f.fraction+1)}"
    let mantissa ← tmp s!"uitofp i64 {mag} to double"
    let scale := ScalarType.f64.format ((1024 - f.bias - f.fraction).toUInt64 <<< 52)
    let small ← tmp s!"fmul double {mantissa}, {scale}"
    let subBits ← tmp s!"bitcast double {small} to i64"
    bits ← tmp s!"select i1 {sub}, i64 {subBits}, i64 {normal}"
  if f.special == .ieee then
    let inf ← tmp s!"icmp eq i64 {mag}, {f.largest+1}"
    bits ← tmp s!"select i1 {inf}, i64 {(0x7ff0000000000000 : Nat)}, i64 {bits}"
  if f.special != .scale then
    let sign ← tmp s!"icmp ugt i64 {w}, {SSA.mask (f.bits-1)}"
    let s ← tmp s!"select i1 {sign}, i64 {SSA.signBit 64}, i64 0"
    bits ← tmp s!"or i64 {bits}, {s}"
  if f.special != .finite then
    let nan ← if f.special == .fnuz then tmp s!"icmp eq i64 {w}, {SSA.signBit f.bits}"
      else tmp s!"icmp ugt i64 {mag}, {f.largest + (if f.special == .ieee then 1 else 0)}"
    bits ← tmp s!"select i1 {nan}, i64 {(0x7ff8000000000000 : Nat)}, i64 {bits}"
  let cast := s!"bitcast i64 {bits} to double"
  if dst == "double" then return cast
  let d ← tmp cast
  return s!"fptrunc double {d} to float"

private def pair (ty call : String) : Build (Array String) := do
  let v ← tmp call
  return #[s!"extractvalue {ty} {v}, 0", s!"extractvalue {ty} {v}, 1"]

private def lower (fn : Call) (args : Array String) (native : Bool) : Build (Array String) := do
  let ret := typeName fn.results
  let src := fn.args[0]!.1
  let x := args[0]!
  let y := args[1]?.getD ""
  let values := (fn.args.zipWith (fun (t, _) v => s!"{t} {v}") args).toList
  let actual := String.intercalate ", " (withMetadata fn.metadata values)
  let mut name := fn.name
  if native then
    match fn.conversion with
    | .truncate r => return #[← pack Intrinsic.binary32 r false src x]
    | .pack f r => return #[← pack f r (fn.args[1]!.2 == .lit 1) src x]
    | .unpack f => return #[← unpack f ret x]
    | .none => pure ()
    if let .int b := src then
      if let some bad := fn.op.forbidden? b then
        if fn.args[1]!.2 == .lit 1 then require s!"icmp ne {src} {x}, {bad}" .intrinsic
      if fn.op == .sshlSat || fn.op == .ushlSat then
        require s!"icmp ult {src} {y}, {b}" .shift
      if fn.op.fixed then
        let .lit scale := fn.args[2]!.2 | unreachable!
        return #[← fixed fn.op b x y scale]
    let fp := if src == .fp .f32 then "f32" else "f64"
    match fn.op with
    | .cos => name := s!"@llvos.cos.{fp}"
    | .sincos => return #[s!"call {src} @llvm.sin.{fp}({actual})", s!"call {src} @llvos.cos.{fp}({actual})"]
    | .copy => return #[s!"select i1 true, {src} {x}, {src} {x}"]
    | .fmuladd => name := s!"@llvm.fma.{fp}"
    | .minnum => name := s!"@llvm.minimumnum.{fp}"
    | .maxnum => name := s!"@llvm.maximumnum.{fp}"
    | .exp10 => return #[s!"call {src} @llvm.pow.{fp}({src} 10.0, {src} {x})"]
    | .powi | .ldexp =>
      let .int b := fn.args[1]!.1 | unreachable!
      if fn.op == .powi then
        let e ← integerCast y b 64
        return #[s!"call {src} @llvos.powi.{src}({src} {x}, i64 {e})"]
      let mut bounded := y
      if b > 32 then
        let hi ← tmp s!"icmp sgt i{b} {y}, 4096"
        let lo ← tmp s!"icmp slt i{b} {y}, -4096"
        let top ← tmp s!"select i1 {hi}, i{b} 4096, i{b} {y}"
        bounded ← tmp s!"select i1 {lo}, i{b} -4096, i{b} {top}"
      let e ← integerCast bounded b 32
      return #[s!"call {src} @llvm.ldexp.{fp}.i32({src} {x}, i32 {e})"]
    | .frexp =>
      let .int b := fn.results[1]! | unreachable!
      let ty := "{ " ++ toString src ++ ", i32 }"
      let results ← pair ty s!"call {ty} @llvm.frexp.{fp}.i32({src} {x})"
      let exponent ← tmp results[1]!
      -- LLVM leaves the exponent unspecified on infinities and NaNs.
      let finite ← tmp s!"call i1 @llvm.is.fpclass.{fp}({src} {x}, i32 504)"
      let e ← integerCast exponent 32 b
      return #[results[0]!, s!"select i1 {finite}, i{b} {e}, i{b} 0"]
    | .sincospi =>
      let arg ← if src == .fp .f32 then tmp s!"fpext float {x} to double" else pure x
      let ty := "{ double, double }"
      let fields ← pair ty s!"call {ty} @llvos.sincospi(double {arg})"
      if src == .fp .f64 then return fields
      return ← fields.mapM fun field => do
        let v ← tmp field
        return s!"fptrunc double {v} to float"
    | .lround | .llround | .lrint | .llrint =>
      -- Out-of-range results of the C integer rounding family are unspecified.
      -- Choose the same saturating result (NaN -> 0) as the reference.
      let mode := if fn.op == .lround || fn.op == .llround then "round" else "roundeven"
      let rounded ← tmp s!"call {src} @llvm.{mode}.{fp}({src} {x})"
      return #[s!"call {ret} @llvm.fptosi.sat.{ret}.{fp}({src} {rounded})"]
    | _ => pure ()
  let call := s!"call {ret} {name}({actual})"
  if fn.results.size == 2 then return ← pair ret call
  return #[call]

def emit (d : Nat) (fn : Call) (native : Bool) (flags : Array String) : String := Id.run do
  let mut before := ""
  let mut args := #[]
  for (ty, v) in fn.args, i in [:fn.args.size] do
    let mut arg := match v with | .lit w => format ty w | .reg _ => v.llvm
    if let (.fp t, .reg r) := (ty, v) then
      let flag := flags[r]?.getD "false"
      if (bitwise fn.op || fn.op == .pack) && flag != "false" then
        let key := s!"arg.{d}.{i}"
        let normalized := s!"%input.{d}.{i}"
        before := before ++ SSA.normalizeFP key t arg normalized flag
        arg := normalized
    if native && runtimeMath fn.op then
      let .fp t := ty | unreachable!
      let input := s!"%math.{d}.{i}"
      before := before ++ s!"  {input} = call {ty} @llvm.arithmetic.fence.{t}({ty} {arg})\n"
      arg := input
    args := args.push arg
  let (rhs, code) := (lower fn args native).run {dst := d}
  let mut ir := before ++ code.text
  for t in fn.results, expr in rhs, i in [:fn.results.size] do
    if let .fp ty := t then
      if flags.isEmpty && !bitwise fn.op then
        ir := ir ++ SSA.fpResult (d+i) ty expr
        continue
    ir := ir ++ s!"  %v{d+i} = {expr}\n"
  return ir

end Builtin
end LLVOS.LLO1.IR
