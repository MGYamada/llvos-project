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

def Expr.llvm : Expr → String
  | .binary op bits x y => s!"{op.mnemonic} i{bits} {x.llvm}, {y.llvm}"
  | .cmp op bits x y => s!"icmp {op.mnemonic} i{bits} {x.llvm}, {y.llvm}"
  | .cast op src dst x => s!"{op.mnemonic} i{src} {x.llvm} to i{dst}"
  | .select b c x y => s!"select i1 {c.llvm}, i{b} {x.llvm}, i{b} {y.llvm}"
  | .external .. => unreachable!

def Phi.llvm (p : Phi) (label : Nat → String) : String :=
  let args := p.inputs.toList.map fun (j, v) => s!"[ {v.llvm}, %{label j} ]"
  s!"  %v{p.dst} = phi i{p.bits} {String.intercalate ", " args}\n"

def Exit.llvm (label : Nat → String) : Exit → String
  | .jump d => s!"  br label %{label d}\n"
  | .branch c t f => s!"  br i1 {c.llvm}, label %{label t}, label %{label f}\n"
  | .switch b v other cs =>
    let rows := cs.toList.map fun (x, d) => s!"    i{b} {x}, label %{label d}\n"
    s!"  switch i{b} {v.llvm}, label %{label other} [\n" ++ String.join rows ++ "  ]\n"
  | .ret (some x) => s!"  ret i64 {x.llvm}\n"
  | .ret none => "  ret void\n"

def kernel (id : Nat) (g : Graph) : String := Id.run do
  let label := fun i : Nat => s!"bb{i}"
  let mut ir := s!"define internal i64 @worker{id}(i64 %v0) alwaysinline " ++ "{\n"
  for b in g, i in [:g.size] do
    ir := ir ++ label i ++ ":\n"
    for p in b.phis do ir := ir ++ p.llvm label
    for (reg, e) in b.body do ir := ir ++ s!"  %v{reg} = {e.llvm}\n"
    ir := ir ++ b.exit.llvm label
  return ir ++ "}\n\n"

end LLVOS.SSA
