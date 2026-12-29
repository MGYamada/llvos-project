module

public import LLVOS.Kernel.IR
public import LLVOS.SSA.Emit

public section

namespace LLVOS.SliceKernel

private def reject (key : String) (code : Nat) (bad : String) : String :=
  s!"  br i1 %{key}, label %{key}ok, label %{key}bad\n{key}bad:\n" ++
  s!"  store i64 {code}, ptr %out\n  store i64 {bad}, ptr %badIndex\n  ret void\n{key}ok:\n"

private def effectIR (k : SliceKernel) (id : Nat) (e : KernelEffect) : String :=
  let key := s!"valid{id}"
  match e with
  | .load j x =>
    let t := k.params[j]!.ty
    let target := if t.isFloat then s!"arg{id}" else s!"v{id}"
    s!"  %{key} = icmp ult i64 {x.llvm}, %v{j+1}\n" ++ reject key (j+1) x.llvm ++
    s!"  %addr{id} = getelementptr i64, ptr %input{j}, i64 {x.llvm}\n" ++
    s!"  %{target} = load i64, ptr %addr{id}\n" ++ SSA.unpack id t
  | .udiv x y | .urem x y =>
    let op := if e matches .udiv .. then "udiv" else "urem"
    s!"  %{key} = icmp ne i64 {y.llvm}, 0\n" ++ reject key (k.params.size+1) "0" ++
    s!"  %v{id} = {op} i64 {x.llvm}, {y.llvm}\n"

/-- RangeWorker ABI. The adapter owns all addresses. Outputs are returned
    as words after the status and failing offset. Only checked read
    arguments produce a pointer load. A separate tail block per edge source
    keeps the phi labels correct when guards split the arithmetic block. -/
def emit (k : SliceKernel) (id : Nat) : String := Id.run do
  let n := k.params.size
  let arg := k.uniform.elim "i64 %unused" (SSA.parameter (n+1))
  let mut ir := s!"define internal void @slice{id}(ptr noalias %out, ptr readonly %lengths, " ++
    s!"i64 %v0, i64 %count, {arg}, ptr readonly %inputs, i64 %packed) " ++ "{\nentry:\n" ++
    "  %badIndex = getelementptr i64, ptr %out, i64 1\n" ++
    s!"  %remaining = alloca i64\n  store i64 {fuel}, ptr %remaining\n"
  if let some t := k.uniform then ir := ir ++ SSA.unpack (n+1) t
  for p in k.params, i in [:n] do
    ir := ir ++ s!"  %len{i} = getelementptr i64, ptr %lengths, i64 {i}\n" ++
      s!"  %v{i+1} = load i64, ptr %len{i}\n"
    if p.mode == .read then
      ir := ir ++ s!"  %slot{i} = getelementptr ptr, ptr %inputs, i64 {i}\n" ++
        s!"  %input{i} = load ptr, ptr %slot{i}\n"
  ir := ir ++ "  br label %bb0\n"
  let mut cursor := 0
  for b in k.graph, i in [:k.graph.size] do
    ir := ir ++ s!"bb{i}:\n"
    for p in b.phis do ir := ir ++ p.llvm (fun j => s!"tail{j}")
    ir := ir ++ s!"  %fuel{i} = load i64, ptr %remaining\n  %more{i} = icmp ne i64 %fuel{i}, 0\n" ++
      reject s!"more{i}" (n+2) "0" ++
      s!"  %next{i} = sub i64 %fuel{i}, 1\n  store i64 %next{i}, ptr %remaining\n"
    for (reg, e) in b.body do
      if e matches .external .. | .fpExternal .. then
        if let some (_, op) := k.effects[cursor]? then ir := ir ++ effectIR k reg op
        cursor := cursor + 1
      else ir := ir ++ e.emit reg
    if b.exit == .ret none then
      ir := ir ++ "  store i64 0, ptr %out\n"
      for x in k.results[i]!, p in k.outputs, j in [:k.outputs.size] do
        let name := s!"answer{i}_{j}"
        let (setup, bits) := SSA.pack name p.ty x
        ir := ir ++ setup ++ s!"  %{name}p = getelementptr i64, ptr %out, i64 {j+2}\n" ++
          s!"  store i64 {bits}, ptr %{name}p\n"
    else ir := ir ++ s!"  br label %tail{i}\ntail{i}:\n"
    ir := ir ++ b.exit.llvm (fun j => s!"bb{j}")
  return ir ++ "}\n\n"

end LLVOS.SliceKernel
