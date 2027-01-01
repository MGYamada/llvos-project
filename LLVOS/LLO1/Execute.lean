module

public import LLVOS.LLO1.Check

public section

namespace LLVOS.LLO1

private def eval (f : Function) (args : Array UInt64)
    (call : Nat → UInt64 → UInt64) : UInt64 := Id.run do
  let mut regs := args
  for e in f.body do
    let v := match e with
      | .binary op x y => op.eval 64 (x.read regs) (y.read regs)
      | .old => args[2]!
      | .call j x => call j (x.read regs)
    regs := regs.push v
  return f.result.read regs

/-- Sequential specification. Work is staged by ticket, not published by launch. -/
def reference (p : Program) (size : Nat) (args : List String) :
    Except String (Option UInt64) := do
  let (_, inputs) ← p.bind size args
  let mut regs := inputs
  let mut data := Array.replicate p.actions.size (#[] : Array UInt64)
  let mut owners := Array.replicate p.actions.size 0
  for a in p.actions, i in [:p.actions.size] do
    let mut result := 0
    match a with
    | .alloc n initial =>
      let len := (n.read regs).toNat
      unless 0 < len && len < 2^60 do throw "invalid allocation length"
      data := data.set! i (Array.replicate len (initial.read regs))
    | .launch k x =>
      let values := data[x]!
      let next := values.mapIdx fun j v =>
        eval p.kernels[k]! #[j.toUInt64, values.size.toUInt64, v] fun fn arg =>
          eval p.functions[fn]! #[arg] (fun _ _ => 0)
      data := data.set! i next
      owners := owners.set! i x
    | .wait t => data := (data.set! owners[t]! data[t]!).set! t #[]
    | .load x offset =>
      let some v := data[x]![(offset.read regs).toNat]? | throw "entry load out of bounds"
      result := v
    | .release x => data := data.set! x #[]
    | .ret v => return v.map (·.read regs)
    regs := regs.push result
  throw "missing entry ret"

private def emitFunction (f : Function) (functions : Array Function)
    (kernel specialized : Bool) : String := Id.run do
  let args := if !kernel then "(i64 %v0)"
    else if specialized then "(i64 %v0, i64 %v1, i64 %v2)"
    else "(ptr \"llvos.borrow\"=\"mut\" \"llvos.element\"=\"i64\" %dst) \"llvos.kernel\""
  let mut ir := s!"define internal i64 {f.name}{args} " ++ "{\n"
  if kernel && !specialized then
    ir := ir ++ "  %v0 = call i64 @llvos.index()\n  %v1 = call i64 @llvos.len(ptr %dst)\n"
  for e in f.body, i in [:f.body.size] do
    let rhs := match e with
      | .binary op x y => s!"{op.mnemonic} i64 {x.llvm}, {y.llvm}"
      | .call j x => s!"call i64 {functions[j]!.name}(i64 {x.llvm})"
      | .old => if specialized then "add i64 %v2, 0" else "call i64 @llvos.load.i64(ptr %dst, i64 %v0)"
    ir := ir ++ s!"  %v{i + if kernel then 3 else 1} = {rhs}\n"
  return ir ++ s!"  ret i64 {f.result.llvm}\n" ++ "}\n"

private def declarations :=
  "declare ptr @llvos.alloc.i64(i64, i64)\ndeclare ptr @llvos.launch(ptr, ptr)\n" ++
  "declare void @llvos.wait(ptr)\ndeclare i64 @llvos.load.i64(ptr, i64)\n" ++
  "declare void @llvos.release(ptr)\ndeclare i64 @llvos.index()\n" ++
  "declare i64 @llvos.len(ptr)\ndeclare i64 @llvos.size()\n"

structure Binding where
  processes : Nat
  rank : Nat
  size : Nat
  inputs : Array UInt64

/-- Both forms come from the same checked operations. The specialized entry
    takes runtime callbacks so ORC has no host symbol search dependency. -/
def emit (p : Program) (binding : Option Binding := none) : String := Id.run do
  let specialized := binding.isSome
  let base := p.parameters.size + 1
  let mut ir := if specialized then "" else declarations
  for f in p.functions do ir := ir ++ emitFunction f p.functions false specialized
  for k in p.kernels do ir := ir ++ emitFunction k p.functions true specialized
  let mut count := ""
  if let some b := binding then
    ir := ir ++ s!"define i64 @{ABI.entry}(ptr %alloc, ptr %launch, ptr %wait, ptr %load, ptr %release) " ++ "{\n"
    count := s!"i64 {b.processes}, i64 {b.rank}, i64 {b.size}, "
    for v in b.inputs, i in [:b.inputs.size] do ir := ir ++ s!"  %v{i} = add i64 0, {v}\n"
  else
    let config := match p.count with
      | .fixed k => toString k
      | .size => "%size"
      | .argument i => s!"%v{i}"
    let args := (List.range p.parameters.size).map (fun i => s!"i64 %v{i}")
    let ty := if p.returnsValue then "i64" else "void"
    ir := ir ++ s!"define {ty} {p.entry}({String.intercalate ", " args}) \"llvos.entry\" \"llvos.system\"=\"{config}\" " ++
      "{\n" ++ s!"  %v{p.parameters.size} = call i64 @llvos.size()\n"
  let callee := fun (name : String) (suffix : String) =>
    if specialized then "%" ++ name else "@llvos." ++ name ++ suffix
  for a in p.actions, i in [:p.actions.size] do
    let line := match a with
      | .alloc n init => s!"%h{i} = call ptr {callee "alloc" ".i64"}({count}i64 {n.llvm}, i64 {init.llvm})"
      | .launch k x => s!"%h{i} = call ptr {callee "launch" ""}(ptr {p.kernels[k]!.name}, ptr %h{x})"
      | .wait t => s!"call void {callee "wait" ""}(ptr %h{t})"
      | .load x n => s!"%v{base+i} = call i64 {callee "load" ".i64"}(ptr %h{x}, i64 {n.llvm})"
      | .release x => s!"call void {callee "release" ""}(ptr %h{x})"
      | .ret (some v) => s!"ret i64 {v.llvm}"
      | .ret none => if specialized then "ret i64 0" else "ret void"
    ir := ir ++ "  " ++ line ++ "\n"
  return ir ++ "}\n"

def specialize (p : Program) (size rank : Nat) (args : List String) :
    Except String (String × Nat × Bool) := do
  let (n, values) ← p.bind size args
  unless rank < size do throw "rank outside MPI world"
  return (emit p (some ⟨n, rank, size, values⟩), n, p.returnsValue)

/-- Decoded data is never treated as executable IR. Regenerate from a
    freshly checked program, including on ranks that own no output. -/
@[export llvos_llo1_prepare]
def prepare (text : String) (size rank : UInt32) (argv : String) : Except String (String × Nat × Bool) := do
  let im ← Image.decode text
  let p ← (check {image := im}).mapError toString
  let args := if argv.isEmpty then [] else argv.splitOn "\n"
  specialize p size.toNat rank.toNat args

end LLVOS.LLO1
