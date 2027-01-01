module

public import LLVOS.SSA
public section

namespace LLVOS.SSA

def Value.llvm : Value → String
  | .reg i => s!"%v{i}"
  | .lit w => toString w

def Binary.mnemonic : Binary → String
  | .add => "add" | .sub => "sub" | .mul => "mul"
  | .band => "and" | .bor => "or" | .bxor => "xor"
  | .udiv => "udiv" | .urem => "urem"
  | .shl => "shl" | .lshr => "lshr" | .ashr => "ashr"

def Predicate.mnemonic : Predicate → String
  | .eq => "eq" | .ne => "ne"
  | .ult => "ult" | .ule => "ule" | .ugt => "ugt" | .uge => "uge"
  | .slt => "slt" | .sle => "sle" | .sgt => "sgt" | .sge => "sge"

def Cast.mnemonic : Cast → String
  | .trunc => "trunc" | .zext => "zext" | .sext => "sext"

def FCmp.mnemonic : FCmp → String
  | .never => "false" | .always => "true"
  | .oeq => "oeq" | .ogt => "ogt" | .oge => "oge"
  | .olt => "olt" | .ole => "ole" | .one => "one"
  | .ord => "ord" | .uno => "uno"
  | .ueq => "ueq" | .ugt => "ugt" | .uge => "uge"
  | .ult => "ult" | .ule => "ule" | .une => "une"

private def Value.typed (v : Value) (t : ScalarType) : String :=
  match v with
  | .lit x => t.format x
  | .reg _ => v.llvm

def Expr.llvm : Expr → String
  | .binary op bits x y => s!"{op.mnemonic} i{bits} {x.llvm}, {y.llvm}"
  | .cmp op bits x y => s!"icmp {op.mnemonic} i{bits} {x.llvm}, {y.llvm}"
  | .cast op src dst x => s!"{op.mnemonic} i{src} {x.llvm} to i{dst}"
  | .select b c x y => s!"select i1 {c.llvm}, i{b} {x.llvm}, i{b} {y.llvm}"
  | .fp op t x y => s!"{op.mnemonic} {t.llvm} {x.typed t}, {y.typed t}"
  | .sqrt t x => s!"call {t.llvm} @llvm.sqrt.{t}({t.llvm} {x.typed t})"
  | .fpCast s t x =>
    let op := if s == .i64 then "uitofp" else if s == .f32 then "fpext" else "fptrunc"
    s!"{op} {s.llvm} {x.typed s} to {t.llvm}"
  | .fcmp op t x y => s!"fcmp {op.mnemonic} {t.llvm} {x.typed t}, {y.typed t}"
  | .fpSelect t c x y => s!"select i1 {c.llvm}, {t.llvm} {x.typed t}, {t.llvm} {y.typed t}"
  | .external .. | .fpExternal .. => unreachable!

def fpResult (i : Nat) (ty : ScalarType) (rhs : String) (normalize := true) : String :=
  if !normalize then s!"  %v{i} = {rhs}\n" else
  let t := ty.llvm
  let nan := if ty == .f32 then "f0x7fc00000" else "f0x7ff8000000000000"
  s!"  %raw{i} = {rhs}\n  %nan{i} = fcmp uno {t} %raw{i}, %raw{i}\n" ++
  s!"  %v{i} = select i1 %nan{i}, {t} {nan}, {t} %raw{i}\n"

/-- A control or slice register can be observed independently. Normalize
    arithmetic and conversions, preserving copied or selected payloads. -/
def Expr.emit (e : Expr) (i : Nat) : String :=
  match e with
  | .fp _ ty .. | .sqrt ty _ | .fpCast _ ty _ => fpResult i ty e.llvm
  | _ => s!"  %v{i} = {e.llvm}\n"

def Graph.usesSqrt (g : Graph) (ty : ScalarType) : Bool :=
  g.any fun b => b.body.any fun (_, e) => if let .sqrt t _ := e then t == ty else false

def Phi.llvm (p : Phi) (label : Nat → String) : String :=
  let args := p.inputs.toList.map fun (j, v) =>
    let x := match p.ty with | .int _ => v.llvm | .fp t => v.typed t
    s!"[ {x}, %{label j} ]"
  s!"  %v{p.dst} = phi {p.ty} {String.intercalate ", " args}\n"

def Exit.llvm (label : Nat → String) : Exit → String
  | .jump d => s!"  br label %{label d}\n"
  | .branch c t f => s!"  br i1 {c.llvm}, label %{label t}, label %{label f}\n"
  | .switch b v other cs =>
    let rows := cs.toList.map fun (x, d) => s!"    i{b} {x}, label %{label d}\n"
    s!"  switch i{b} {v.llvm}, label %{label other} [\n" ++ String.join rows ++ "  ]\n"
  | .ret (some x) => s!"  ret i64 {x.llvm}\n"
  | .ret none => "  ret void\n"

def parameter (i : Nat) (ty : ScalarType) : String :=
  if ty == .i64 then s!"i64 %v{i}" else s!"i64 %arg{i}"

def unpack (i : Nat) : ScalarType → String
  | .i64 => ""
  | .f32 => s!"  %lo{i} = trunc i64 %arg{i} to i32\n  %v{i} = bitcast i32 %lo{i} to float\n"
  | .f64 => s!"  %v{i} = bitcast i64 %arg{i} to double\n"

/-- Pack a typed operand for a word callback. Literal operands are already
    encoded bits. No conversion is allowed to quiet a copied NaN. -/
def pack (name : String) (ty : ScalarType) (v : Value) : String × String :=
  match ty, v with
  | .i64, _ | _, .lit _ => ("", v.llvm)
  | .f32, _ =>
    (s!"  %{name}lo = bitcast float {v.llvm} to i32\n  %{name} = zext i32 %{name}lo to i64\n", s!"%{name}")
  | .f64, _ => (s!"  %{name} = bitcast double {v.llvm} to i64\n", s!"%{name}")

def returnWord (ty : ScalarType) (v : String) : String :=
  match ty with
  | .i64 => s!"  ret i64 {v}\n"
  | .f32 => s!"  %bits = bitcast float {v} to i32\n" ++
      "  %word = zext i32 %bits to i64\n  ret i64 %word\n"
  | .f64 => s!"  %word = bitcast double {v} to i64\n  ret i64 %word\n"

/-- Only a phi or select can mix a copied NaN with a computed one.
    Carry their provenance as an i1 along the same edges. A single exit
    normalizes arithmetic results and leaves every copied bit intact. -/
def kernel (id : Nat) (g : Graph) (inputs : Array ScalarType) (output : ScalarType) : String := Id.run do
  let label := fun i : Nat => s!"bb{i}"
  let signature := String.intercalate ", " (inputs.toList.zipIdx.map fun (t, i) => parameter i t)
  let mut ir := s!"define internal i64 @worker{id}({signature}) alwaysinline " ++ "{\n"
  let mut moves := Array.replicate (registers g inputs.size) false
  if output.isFloat then
    for b in g do
      for p in b.phis do
        if p.ty matches .fp _ then moves := moves.set! p.dst true
      for (reg, e) in b.body do
        if e matches .fpSelect .. then moves := moves.set! reg true
  let computed := fun v : Value => match v with
    | .lit _ => "false"
    | .reg i => if i < inputs.size then "false" else if moves[i]! then s!"%computed{i}" else "true"
  let mut returns := #[]
  let mut flags := #[]
  for b in g, i in [:g.size] do
    ir := ir ++ label i ++ ":\n"
    if i == 0 then
      for ty in inputs, j in [:inputs.size] do ir := ir ++ unpack j ty
    for p in b.phis do
      ir := ir ++ p.llvm label
      if moves[p.dst]! then
        let args := p.inputs.toList.map fun (j, v) => s!"[ {computed v}, %{label j} ]"
        ir := ir ++ s!"  %computed{p.dst} = phi i1 {String.intercalate ", " args}\n"
    for (reg, e) in b.body do
      ir := ir ++ s!"  %v{reg} = {e.llvm}\n"
      if output.isFloat then
        if let .fpSelect _ c x y := e then
          ir := ir ++ s!"  %computed{reg} = select i1 {c.llvm}, i1 {computed x}, i1 {computed y}\n"
    if output.isFloat then
      if let .ret (some v) := b.exit then
        returns := returns.push s!"[ {v.typed output}, %{label i} ]"
        flags := flags.push s!"[ {computed v}, %{label i} ]"
        ir := ir ++ "  br label %return\n"
        continue
    ir := ir ++ b.exit.llvm label
  if !returns.isEmpty then
    let t := output.llvm
    let nan := if output == .f32 then "f0x7fc00000" else "f0x7ff8000000000000"
    ir := ir ++ s!"return:\n  %raw = phi {t} {String.intercalate ", " returns.toList}\n" ++
      s!"  %computed = phi i1 {String.intercalate ", " flags.toList}\n" ++
      s!"  %nan = fcmp uno {t} %raw, %raw\n  %normalize = and i1 %computed, %nan\n" ++
      s!"  %result = select i1 %normalize, {t} {nan}, {t} %raw\n" ++ returnWord output "%result"
  return ir ++ "}\n\n"

end LLVOS.SSA
