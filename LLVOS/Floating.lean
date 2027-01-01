module

public import LLVOS.ABI

public import Lean.Data.Json.FromToJson.Basic

@[expose] public section

/-! Values travel across the worker ABI as words. Only arithmetic and
    conversions interpret those words. In particular, a copy must not call
    Float.ofBits: Lean canonicalizes NaNs on the way into and out of Float. -/

namespace LLVOS

inductive ScalarType where
  | i64 | f32 | f64
  deriving Repr, DecidableEq, Inhabited, Lean.FromJson, Lean.ToJson

instance : ToString ScalarType where
  toString
    | .i64 => "i64"
    | .f32 => "f32"
    | .f64 => "f64"

def ScalarType.llvm : ScalarType → String
  | .i64 => "i64"
  | .f32 => "float"
  | .f64 => "double"

def ScalarType.isFloat (t : ScalarType) : Bool := t != .i64

/-- Runtime tag, independent of the size of the wire representation. -/
def ScalarType.code : ScalarType → Nat
  | .i64 => ABI.scalar.i64
  | .f32 => ABI.scalar.f32
  | .f64 => ABI.scalar.f64

def ScalarType.bytes (t : ScalarType) : Nat := if t == .f32 then 4 else 8

def ScalarType.valid (t : ScalarType) (x : UInt64) : Bool :=
  t != .f32 || x == x.toUInt32.toUInt64

def ScalarType.format (ty : ScalarType) (x : UInt64) : String :=
  match ty with
  | .i64 => toString x
  | .f32 => "f0x" ++ x.toUInt32.toBitVec.toHex
  | .f64 => "f0x" ++ x.toBitVec.toHex

inductive FPOp where
  | add | sub | mul | div
  deriving Repr, DecidableEq, Lean.FromJson, Lean.ToJson

def FPOp.mnemonic : FPOp → String
  | .add => "fadd"
  | .sub => "fsub"
  | .mul => "fmul"
  | .div => "fdiv"

def FPOp.apply [Add α] [Sub α] [Mul α] [Div α] (op : FPOp) (a b : α) : α :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => a / b

/-- Arithmetic results use the canonical positive quiet NaN of their width.
    Keep this rule explicit, independent of the host NaN propagation order. -/
def encode32 (x : Float32) : UInt64 :=
  if x.isNaN then 0x7fc00000 else x.toBits.toUInt64

def encode64 (x : Float) : UInt64 :=
  if x.isNaN then 0x7ff8000000000000 else x.toBits

def sqrtWord (ty : ScalarType) (x : UInt64) : UInt64 :=
  match ty with
  | .f32 => encode32 (Float32.ofBits x.toUInt32).sqrt
  | .f64 => encode64 (Float.ofBits x).sqrt
  | .i64 => panic! "integer type on floating-point square root"

def FPOp.eval (op : FPOp) (ty : ScalarType) (x y : UInt64) : UInt64 :=
  match ty with
  | .f32 => encode32 (op.apply (Float32.ofBits x.toUInt32) (Float32.ofBits y.toUInt32))
  | .f64 => encode64 (op.apply (Float.ofBits x) (Float.ofBits y))
  | .i64 => panic! "integer type on floating-point arithmetic"

/-- Convert in a single rounding step. Going through f64 for uitofp to f32
    can round twice (for example, on 2^53 + 2^29 + 1). -/
def castWord (src dst : ScalarType) (x : UInt64) : UInt64 :=
  match src, dst with
  | .i64, .f32 => encode32 x.toFloat32
  | .i64, .f64 => encode64 x.toFloat
  | .f32, .f64 => encode64 (Float32.ofBits x.toUInt32).toFloat
  | .f64, .f32 => encode32 (Float.ofBits x).toFloat32
  | _, _ => panic! "invalid scalar conversion"

inductive FieldOp where
  | add | mul
  deriving Repr, DecidableEq, Lean.FromJson, Lean.ToJson

def FieldOp.code : FieldOp → Nat
  | .add => ABI.field.add
  | .mul => ABI.field.mul

def FieldOp.eval (op : FieldOp) (ty : ScalarType) (x y : UInt64) : UInt64 :=
  match op with
  | .add => FPOp.add.eval ty x y
  | .mul => FPOp.mul.eval ty x y

/-- IEEE maximum, propagating NaNs. Return the original operand on ordinary
    ties and prefer positive zero. Single leaves never enter this function. -/
def maxWord (ty : ScalarType) (x y : UInt64) : UInt64 :=
  if ty == .i64 then max x y else
  let decode := fun v : UInt64 => if ty == .f32 then (Float32.ofBits v.toUInt32).toFloat else Float.ofBits v
  let a := decode x
  let b := decode y
  if a.isNaN || b.isNaN then (if ty == .f32 then 0x7fc00000 else 0x7ff8000000000000)
  else if a == b then min x y
  else if a < b then y else x

end LLVOS
