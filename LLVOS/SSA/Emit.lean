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

def normalizeFP (name : String) (ty : ScalarType) (x dst computed : String) : String :=
  let t := ty.llvm
  let nan := if ty == .f32 then "f0x7fc00000" else "f0x7ff8000000000000"
  let check := if computed == "true" then s!"  %nan{name} = fcmp uno {t} {x}, {x}\n"
    else s!"  %uno{name} = fcmp uno {t} {x}, {x}\n  %nan{name} = and i1 %uno{name}, {computed}\n"
  check ++ s!"  {dst} = select i1 %nan{name}, {t} {nan}, {t} {x}\n"

def fpResult (i : Nat) (ty : ScalarType) (rhs : String) : String :=
  s!"  %raw{i} = {rhs}\n" ++ normalizeFP (toString i) ty s!"%raw{i}" s!"%v{i}" "true"

/-- A control or slice register can be observed independently. Normalize
    arithmetic and conversions, preserving copied or selected payloads. -/
def Expr.emit (e : Expr) (i : Nat) : String :=
  match e with
  | .fp _ ty .. | .sqrt ty _ | .fpCast _ ty _ => fpResult i ty e.llvm
  | _ => s!"  %v{i} = {e.llvm}\n"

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
  | .ret => "  ret void\n"

end LLVOS.SSA
