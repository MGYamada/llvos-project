module

public import LLVOS.Floating

@[expose] public section

/-! Numeric SSA shared by the verified worker subset and orchestration.
    Integer widths and floating-point formats remain distinct even when
    their storage widths agree.
    All labels and registers are allocated by the compiler. -/

namespace LLVOS.SSA
open Lean

inductive Value where
  | reg (id : Nat)
  | lit (word : UInt64)
  deriving Inhabited, DecidableEq, Repr, FromJson, ToJson

inductive Binary where
  | add | sub | mul | band | bor | bxor | shl | lshr | ashr | udiv | urem
  deriving Inhabited, DecidableEq, Repr, FromJson, ToJson

inductive Predicate where
  | eq | ne | ult | ule | ugt | uge | slt | sle | sgt | sge
  deriving Inhabited, DecidableEq, Repr, FromJson, ToJson

inductive Cast where
  | trunc | zext | sext
  deriving Inhabited, DecidableEq, Repr, FromJson, ToJson

inductive Ty where
  | int (bits : Nat)
  | fp (format : ScalarType)
  deriving Inhabited, DecidableEq, Repr

def Ty.ofScalar (t : ScalarType) : Ty := if t == .i64 then .int 64 else .fp t

instance : ToString Ty where
  toString
    | .int b => s!"i{b}"
    | .fp t => t.llvm

inductive FCmp where
  | never | oeq | ogt | oge | olt | ole | one | ord
  | uno | ueq | ugt | uge | ult | ule | une | always
  deriving Inhabited, DecidableEq, Repr, FromJson, ToJson

def FCmp.test (op : FCmp) (ty : ScalarType) (x y : UInt64) : Bool :=
  -- Widening binary32 values for comparison is exact. Never store the
  -- converted operands back into the register file.
  let decode := fun v : UInt64 => if ty == .f32 then (Float32.ofBits v.toUInt32).toFloat
    else Float.ofBits v
  let a := decode x
  let b := decode y
  let unordered := a.isNaN || b.isNaN
  match op with
  | .never => false
  | .always => true
  | .ord => !unordered
  | .uno => unordered
  | .oeq => a == b
  | .ogt => a > b
  | .oge => a ≥ b
  | .olt => a < b
  | .ole => a ≤ b
  | .one => !unordered && a != b
  | .ueq => unordered || a == b
  | .ugt => unordered || a > b
  | .uge => unordered || a ≥ b
  | .ult => unordered || a < b
  | .ule => unordered || a ≤ b
  | .une => a != b

inductive Expr where
  | binary (op : Binary) (bits : Nat) (x y : Value)
  | cmp (op : Predicate) (bits : Nat) (x y : Value)
  | cast (op : Cast) (src dst : Nat) (x : Value)
  | select (bits : Nat) (c x y : Value)
  | fp (op : FPOp) (ty : ScalarType) (x y : Value)
  | sqrt (ty : ScalarType) (x : Value)
  | fpCast (src dst : ScalarType) (x : Value)
  | fcmp (op : FCmp) (ty : ScalarType) (x y : Value)
  | fpSelect (ty : ScalarType) (c x y : Value)
  /-- A checked runtime callback, never available to LLVM workers. -/
  | external (bits : Nat)
  | fpExternal (ty : ScalarType)
  deriving Inhabited, DecidableEq, Repr, FromJson, ToJson

structure Phi where
  dst : Nat
  ty : Ty
  inputs : Array (Nat × Value)
  deriving Inhabited, DecidableEq, Repr

/-- Retain the original integer phi encoding exactly. -/
instance : ToJson Phi where
  toJson p :=
    let tag := match p.ty with
      | .int b => ("bits", toJson b)
      | .fp t => ("float", toJson t)
    Json.mkObj [("dst", toJson p.dst), tag, ("inputs", toJson p.inputs)]

instance : FromJson Phi where
  fromJson? j := do
    let ty ← if (← j.getObj?).contains "bits" then Ty.int <$> j.getObjValAs? Nat "bits"
      else Ty.fp <$> j.getObjValAs? ScalarType "float"
    return ⟨← j.getObjValAs? Nat "dst", ty, ← j.getObjValAs? (Array (Nat × Value)) "inputs"⟩

inductive Exit where
  | jump (dest : Nat)
  | branch (c : Value) (yes no : Nat)
  | switch (bits : Nat) (v : Value) (other : Nat) (cases : Array (UInt64 × Nat))
  | ret (v : Option Value)
  deriving Inhabited, DecidableEq, Repr, FromJson, ToJson

structure Block where
  phis : Array Phi
  body : Array (Nat × Expr)
  exit : Exit
  deriving Inhabited, DecidableEq, Repr, FromJson, ToJson

abbrev Graph := Array Block

def Expr.ty : Expr → Ty
  | .binary _ b .. | .select b .. | .cast _ _ b _ | .external b => .int b
  | .cmp .. | .fcmp .. => .int 1
  | .fp _ t .. | .sqrt t .. | .fpCast _ t .. | .fpSelect t .. | .fpExternal t => .fp t

def Expr.uses : Expr → List (Ty × Value)
  | .binary _ b x y | .cmp _ b x y => [(.int b, x), (.int b, y)]
  | .cast _ b _ x => [(.int b, x)]
  | .select b c x y => [(.int 1, c), (.int b, x), (.int b, y)]
  | .fp _ t x y | .fcmp _ t x y => [(.fp t, x), (.fp t, y)]
  | .sqrt t x => [(.fp t, x)]
  | .fpCast s _ x => [(.ofScalar s, x)]
  | .fpSelect t c x y => [(.int 1, c), (.fp t, x), (.fp t, y)]
  | .external .. | .fpExternal .. => []

def Exit.targets : Exit → List Nat
  | .jump d => [d]
  | .branch _ t f => [t, f]
  | .switch _ _ d cases => d :: cases.toList.map Prod.snd
  | .ret _ => []

def Exit.usesFor (output : ScalarType) : Exit → List (Ty × Value)
  | .branch c .. => [(.int 1, c)]
  | .switch b v .. => [(.int b, v)]
  | .ret (some v) => [(.ofScalar output, v)]
  | _ => []

def Exit.uses := Exit.usesFor .i64

def validWidth (b : Nat) : Bool := 0 < b && b ≤ 64

def mask (bits : Nat) : UInt64 := (2^bits - 1 : Nat).toUInt64

def signBit (bits : Nat) : UInt64 := (2^(bits-1) : Nat).toUInt64

def signedKey (bits : Nat) (x : UInt64) : UInt64 := x ^^^ signBit bits

def signExtend (bits : Nat) (x : UInt64) : UInt64 :=
  signedKey bits x - signBit bits

def Binary.eval (op : Binary) (b : Nat) (x y : UInt64) : UInt64 :=
  let result := match op with
    | .add => x + y
    | .sub => x - y
    | .mul => x * y
    | .band => x &&& y
    | .bor => x ||| y
    | .bxor => x ^^^ y
    | .udiv => x / y
    | .urem => x % y
    | .shl => x <<< y
    | .lshr => x >>> y
    | .ashr =>
      let m := mask b
      if x < signBit b then x >>> y else m ^^^ ((m ^^^ x) >>> y)
  result &&& mask b

def Predicate.test (op : Predicate) (b : Nat) (x y : UInt64) : Bool :=
  match op with
  | .eq => x == y
  | .ne => x != y
  | .ult => x < y
  | .ule => x ≤ y
  | .ugt => x > y
  | .uge => x ≥ y
  | .slt => signedKey b x < signedKey b y
  | .sle => signedKey b x ≤ signedKey b y
  | .sgt => signedKey b x > signedKey b y
  | .sge => signedKey b x ≥ signedKey b y

def Value.read (regs : Array UInt64) : Value → UInt64
  | .lit x => x
  | .reg i => regs[i]!

def Expr.eval (regs : Array UInt64) : Expr → UInt64
  | .binary op b x y => op.eval b (x.read regs) (y.read regs)
  | .cmp op b x y => (op.test b (x.read regs) (y.read regs)).toUInt64
  | .cast op src dst x =>
    (if op == .sext then signExtend src (x.read regs) else x.read regs) &&& mask dst
  | .select _ c x y => if c.read regs == 1 then x.read regs else y.read regs
  | .fp op ty x y => op.eval ty (x.read regs) (y.read regs)
  | .sqrt ty x => sqrtWord ty (x.read regs)
  | .fpCast src dst x => castWord src dst (x.read regs)
  | .fcmp op ty x y => (op.test ty (x.read regs) (y.read regs)).toUInt64
  | .fpSelect _ c x y => if c.read regs == 1 then x.read regs else y.read regs
  | .external _ | .fpExternal _ => 0  -- replaced with the effect result in boot

/-- All operands use the pre-edge register file, including on self edges. -/
def enter (phis : Array Phi) (pred : Nat) (regs : Array UInt64) : Except String (Array UInt64) := do
  -- Snapshot just the incoming values. The writes can then reuse the
  -- register array even on a back edge with simultaneous assignments.
  let mut inputs := #[]
  for p in phis do
    let some (_, v) := p.inputs.find? (·.1 == pred) | throw "missing phi input"
    inputs := inputs.push (p.dst, v.read regs)
  let mut result := regs
  for (dst, x) in inputs do result := result.set! dst x
  return result

def Exit.next (regs : Array UInt64) : Exit → Option Nat
  | .jump d => some d
  | .branch c t f => some (if c.read regs == 1 then t else f)
  | .switch _ v d cs => some (((cs.find? (·.1 == v.read regs)).map Prod.snd).getD d)
  | .ret _ => none

def registers (g : Graph) (args : Nat) : Nat :=
  g.foldl (fun k b => k + b.phis.size + b.body.size) args

structure State where
  regs : Array UInt64
  pc : Nat := 0
  pred : Nat := 0
  position : Nat := 0

/-- Simultaneous phi assignments occur on entry. A transition then
    evaluates one ordinary instruction or the terminator, never a loop. -/
def step (g : Graph) (s : State) : Except String (Sum UInt64 State) := do
  let some b := g[s.pc]? | throw "missing worker block"
  let regs ← if s.position == 0 then enter b.phis s.pred s.regs else pure s.regs
  if let some (dst, e) := b.body[s.position]? then
    return .inr { s with regs := regs.set! dst (e.eval regs), position := s.position + 1 }
  if let some target := b.exit.next regs then
    return .inr { regs, pc := target, pred := s.pc }
  let .ret (some v) := b.exit | throw "worker needs a value"
  return .inl (v.read regs)

/-- Consume each state exactly once. A for-loop with an early return retains
    the old state during step, forcing a full register copy on each write. -/
def run.go (g : Graph) (s : State) : Nat → Except String UInt64
  | 0 => .error "worker reference execution exhausted its instruction limit"
  | fuel + 1 =>
    match step g s with
    | .error msg => .error msg
    | .ok (.inl x) => .ok x
    | .ok (.inr next) => run.go g next fuel

/-- A reference run is bounded independently of verification. Native code
    retains the LLVM loop and does not impose this interpreter limit. -/
def runArgs (g : Graph) (args : Array UInt64) (fuel : Nat := 1000000) : Except String UInt64 :=
  run.go g { regs := args ++ Array.replicate (registers g 0) 0 } fuel

def run (g : Graph) (arg : UInt64) (fuel : Nat := 1000000) : Except String UInt64 :=
  runArgs g #[arg] fuel

end LLVOS.SSA
