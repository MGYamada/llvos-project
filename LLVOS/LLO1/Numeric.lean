module

public import LLVOS.LLO1.Program

@[expose] public section

namespace LLVOS.LLO1
open SSA (Ty mask signBit signedKey)
open ABI (Access Fault)

def magnitude (width : Nat) (n : UInt64) : UInt64 :=
  if n < signBit width then n else (0 - n) &&& mask width

def divide (signed rem : Bool) (width : Nat) (x y : UInt64) : Except Fault UInt64 := do
  if y == 0 || (signed && x == signBit width && y == mask width) then throw .division
  if !signed then return if rem then x % y else x / y
  let a := magnitude width x
  let b := magnitude width y
  let negative := (x >= signBit width) != (!rem && y >= signBit width)
  let result := if rem then a % b else a / b
  return if negative then (0 - result) &&& mask width else result

def intToFP (signed : Bool) (b : Nat) (ty : ScalarType) (x : UInt64) : UInt64 :=
  if signed && x >= signBit b then
    castWord .i64 ty (magnitude b x) ||| signBit (ty.bytes * 8)
  else castWord .i64 ty x

def extreme (ty : ScalarType) (max : Bool) (x y : UInt64) : UInt64 :=
  if SSA.FCmp.uno.test ty x y then
    if ty == .f32 then 0x7fc00000 else 0x7ff8000000000000
  else if SSA.FCmp.oeq.test ty x y then
    -- Equal non-NaNs have identical bits except for the sign of zero.
    if max then x &&& y else x ||| y
  else if SSA.FCmp.ogt.test ty x y == max then x else y

def combine (op : Access) (ty : Ty) (x y : UInt64) : UInt64 :=
  match ty with
  | .int b => match op with
    | .add => (x + y) &&& mask b
    | .mul => (x * y) &&& mask b
    | .smax => if signedKey b x > signedKey b y then x else y
    | .smin => if signedKey b x < signedKey b y then x else y
    | .umax => max x y
    | .umin => min x y
    | _ => y
  | .fp t => match op with
    | .add => FPOp.add.eval t x y
    | .mul => FPOp.mul.eval t x y
    | .max | .min => extreme t (op == .max) x y
    | _ => y

abbrev Words := Array UInt64
abbrev Call := Nat → Words → Nat → Except Fault (Words × Nat)

def Expr.eval (e : Expr) (regs : Words) (left : Nat) (call : Call) : Except Fault (UInt64 × Nat) := do
  match e with
  | .pureOp op =>
    if let .binary k b _ y := op then
      if [.shl, .lshr, .ashr].contains k && (y.read regs).toNat >= b then throw .shift
    return (op.eval regs, left)
  | .division signed rem b x y => return (← divide signed rem b (x.read regs) (y.read regs), left)
  | .intToFP signed b ty v => return (LLO1.intToFP signed b ty (v.read regs), left)
  | .call fn _ args =>
    let (results, remain) ← call fn (args.map fun (_, v) => v.read regs) left
    return (results[0]!, remain)

end LLVOS.LLO1
