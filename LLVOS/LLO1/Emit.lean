module

public import LLVOS.LLO1.Transfer
import LLVOS.LLO1.Outline
import LLVOS.LLO1.IntrinsicIR

public section

namespace LLVOS.LLO1

structure Binding where
  processes : Nat
  rank : Nat
  size : Nat
  inputs : Array UInt64

namespace IR
open SSA (Ty Value)
open ABI (Access Fault)

-- Generate the launch hint and the kernel offset from a single analysis.
private structure Specialization extends Binding where
  reads : Array (Array ABI.Read)

private def joined (xs : Array String) := String.intercalate ", " xs.toList

private def val (ty : Ty) (v : Value) : String := match v with
  | .reg _ => v.llvm
  | .lit x => format ty x

private def typed (p : Ty × Value) := s!"{p.1} {val p.1 p.2}"

private def resultType (ts : Array Ty) : String :=
  if ts.isEmpty then "void" else if ts.size == 1 then toString ts[0]!
  else "{ " ++ joined (ts.map toString) ++ " }"

private def formal (i : Nat) (p : Param) : String :=
  if p.access == .scalar then s!"{p.ty} %v{i}" else
    let mode := if p.access.reducing then s!"reduce({p.access.name})" else p.access.name
    s!"ptr \"llvos.borrow\"=\"{mode}\" \"llvos.element\"=\"{p.ty}\" %h{i}"

private def declarations : String := Id.run do
  let mut ir := "declare ptr @llvos.launch(ptr, ...)\ndeclare void @llvos.wait(ptr)\n" ++
    "declare { ptr, ptr } @llvos.split(ptr, i64)\ndeclare ptr @llvos.merge(ptr, ptr)\n" ++
    "declare void @llvos.release(ptr)\ndeclare i64 @llvos.index()\n" ++
    "declare i64 @llvos.len(ptr)\ndeclare i64 @llvos.size()\n"
  for ty in ["i8", "i16", "i32", "i64", "float", "double"] do
    ir := ir ++ s!"declare ptr @llvos.alloc.{ty}(i64, {ty})\ndeclare {ty} @llvos.load.{ty}(ptr, i64)\n"
  return ir

private def sourceHeader (p : Program) (kind : Kind) (f : Function) : String := Id.run do
  let args := joined (f.params.mapIdx formal)
  let attr := match kind with
    | .entry =>
      let config := match p.count with
        | .fixed k => toString k
        | .size => "%size"
        | .argument i => s!"%v{i}"
      s!" \"llvos.entry\" \"llvos.system\"=\"{config}\""
    | .kernel => " \"llvos.kernel\""
    | .helper => ""
  let linkage := if kind == .entry then "" else "internal "
  let mut ir := s!"define {linkage}{resultType f.results} {f.name}({args}){attr} " ++ "{\nstart:\n"
  for a in f.params, i in [:f.params.size] do
    if a.access != .scalar then ir := ir ++ s!"  %v{i} = call i64 @llvos.len(ptr %h{i})\n"
  if kind != .helper then
    let builtin := if kind == .entry then "size" else "index"
    ir := ir ++ s!"  %v{f.params.size} = call i64 @llvos.{builtin}()\n"
  return ir

private def sourceAction (p : Program) : Action → String
  | .alloc d t n x => s!"  %h{d} = call ptr @llvos.alloc.{t}(i64 {n.llvm}, {t} {val t x})\n"
  | .split l r x k =>
    let ty := "{ ptr, ptr }"
    s!"  %pair{l} = call {ty} @llvos.split(ptr %h{x}, i64 {k.llvm})\n" ++
    s!"  %h{l} = extractvalue {ty} %pair{l}, 0\n  %h{r} = extractvalue {ty} %pair{l}, 1\n"
  | .merge d l r => s!"  %h{d} = call ptr @llvos.merge(ptr %h{l}, ptr %h{r})\n"
  | .launch d k args =>
    let actual := args.map fun a => match a with
      | .scalar t v => typed (t, v)
      | .slice id .. => s!"ptr %h{id}"
    s!"  %h{d} = call ptr (ptr, ...) @llvos.launch(ptr {p.kernels[k]!.name}, {joined actual})\n"
  | .wait t => s!"  call void @llvos.wait(ptr %h{t})\n"
  | .release x => s!"  call void @llvos.release(ptr %h{x})\n"
  | .load d ty x n => s!"  %v{d} = call {ty} @llvos.load.{ty}(ptr %h{x}, i64 {n.llvm})\n"
  | .calc .. | .intrinsic .. => unreachable!

private def sourceReturn (results : Array (Ty × Value)) (block : Nat) : String := Id.run do
  if results.isEmpty then return "  ret void\n"
  if results.size == 1 then return s!"  ret {typed results[0]!}\n"
  let ty := resultType (results.map Prod.fst)
  let mut before := "poison"
  let mut ir := ""
  for x in results, i in [:results.size] do
    let name := s!"%tuple{block}_{i}"
    ir := ir ++ s!"  {name} = insertvalue {ty} {before}, {typed x}, {i}\n"
    before := name
  return ir ++ s!"  ret {ty} {before}\n"

-- Keep all scalar computation in LLVM. Only the runtime boundary uses a
-- uniform 64-bit slot. Array reads use typed GEP and the actual element size.
private def packOperand (name : String) (ty : Ty) (x : String) : String × String := Id.run do
  match ty with
  | .int 64 => return ("", x)
  | .int b => return (s!"  %{name} = zext i{b} {x} to i64\n", "%" ++ name)
  | .fp t =>
    let bits := t.bytes * 8
    let ir := s!"  %{name}i = bitcast {ty} {x} to i{bits}\n"
    if bits == 64 then return (ir, s!"%{name}i")
    return (ir ++ s!"  %{name} = zext i32 %{name}i to i64\n", "%" ++ name)

private def pack (name : String) (ty : Ty) (x : Value) := packOperand name ty (val ty x)

private def unpack (d : Nat) (ty : Ty) (word : String) : String := match ty with
  | .int 64 => s!"  %v{d} = add i64 0, {word}\n"
  | .int b => s!"  %v{d} = trunc i64 {word} to i{b}\n"
  | .fp .f32 =>
    s!"  %narrow{d} = trunc i64 {word} to i32\n  %v{d} = bitcast i32 %narrow{d} to float\n"
  | .fp _ => s!"  %v{d} = bitcast i64 {word} to double\n"

private def put (base ty : String) (slot : Nat) (name v : String) : String :=
  s!"  %{name} = getelementptr {ty}, ptr %{base}, i64 {slot}\n  store {ty} {v}, ptr %{name}\n"

private def get (base ty : String) (slot : Nat) (name : String) : String :=
  s!"  %{name}.addr = getelementptr {ty}, ptr %{base}, i64 {slot}\n" ++
  s!"  %{name} = load {ty}, ptr %{name}.addr\n"

private def tick (i : Nat) : String :=
  s!"  %fuel{i} = load i64, ptr %budget\n  %room{i} = icmp ne i64 %fuel{i}, 0\n" ++
  guardIR s!"fuel{i}" s!"%room{i}" (toString Fault.limit.code) ++
  s!"  %left{i} = sub i64 %fuel{i}, 1\n  store i64 %left{i}, ptr %budget\n"

private def entryStorage (p : Program) : String := Id.run do
  let width := p.kernels.foldl (fun n k => max n k.params.size) 1
  let mut ir := "  %second = alloca ptr\n" ++
    s!"  %handles = alloca ptr, i64 {width}\n  %args = alloca i64, i64 {2 * width}\n" ++
    s!"  %modes = alloca i64, i64 {width}\n  %reads = alloca i8, i64 {width}\n"
  for name in ABI.callbacks, slot in [:ABI.callbacks.size] do ir := ir ++ get "ops" "ptr" slot name
  return ir

-- Follow copies through the selected edge and scalar calls. Normalize at
-- kernel results and before operations that can inspect NaN bits.
-- Assign the shadow SSA names first, including those used on back edges.
private def origins (kind : Kind) (f : Function) : Array String := Id.run do
  let mut flags := Array.replicate f.slots "false"
  if kind == .helper then
    for a in f.params, i in [:f.params.size] do
      if a.ty matches .fp _ then flags := flags.set! i s!"%computed{i}"
  for b in f.blocks do
    for phi in b.phis do
      if phi.ty matches .fp _ then flags := flags.set! phi.dst s!"%computed{phi.dst}"
    for a in b.body do
      match a with
      | .intrinsic d fn =>
        if !Builtin.bitwise fn.op then
          for t in fn.results, i in [:fn.results.size] do
            if t matches .fp _ then flags := flags.set! (d+i) "true"
      | .calc d (.pureOp (.fp ..))
      | .calc d (.pureOp (.fpCast ..)) => flags := flags.set! d "true"
      | .calc d (.pureOp (.fpSelect ..)) | .calc d (.call _ (.fp _) _) =>
        flags := flags.set! d s!"%computed{d}"
      | _ => pure ()
  return flags

-- Entry operands have already been normalized by the eager scalar emitter.
private def origin (flags : Array String) : Value → String
  | .lit _ => "false"
  | .reg i => flags[i]?.getD "false"

private def scratch (p : Program) : String :=
  "  %scratch = alloca i64\n" ++
    if p.functions.any (fun f => f.results.any (· matches .fp _)) then
      "  %scratchFlag = alloca i1\n"
    else ""

private def nativeHeader (p : Program) (bind : Binding) (kind : Kind) (f : Function)
    (reads : Array ABI.Read) : String := Id.run do
  let mut ir := ""
  match kind with
  | .entry =>
    ir := s!"define i32 @{ABI.entry}(ptr %ctx, ptr %out, ptr %ops) \"llvos.lowered\" " ++ "{\nstart:\n"
    ir := ir ++ entryStorage p ++ "  %budget = alloca i64\n  store i64 -1, ptr %budget\n"
    for a in f.params, i in [:f.params.size] do
      if a.access != .scalar then
        ir := ir ++ s!"  %h{i} = call ptr %external(ptr %ctx, i64 {i})\n"
      let t := if a.access == .scalar then a.ty else Ty.int 64
      ir := ir ++ unpack i t (toString bind.inputs[i]!)
    ir := ir ++ unpack f.params.size (.int 64) (toString bind.size)
  | .kernel =>
    ir := s!"define internal i32 {f.name}(i64 %v{f.params.size}, ptr %args, ptr %views, ptr %out, ptr %budget) \"llvos.compute\" " ++
      "{\nstart:\n"
    for a in f.params, i in [:f.params.size] do
      ir := ir ++ get "args" "i64" i s!"arg{i}"
      if a.access == .scalar then ir := ir ++ unpack i a.ty s!"%arg{i}"
      else ir := ir ++ unpack i (.int 64) s!"%arg{i}" ++ get "views" "ptr" i s!"view{i}"
      if reads[i]! == .index then
        ir := ir ++ get "args" "i64" (f.params.size + i) s!"base{i}" ++
          s!"  %local{i} = sub i64 %v{f.params.size}, %base{i}\n"
  | .helper =>
    let mut args := #["ptr %budget", "ptr %out"] ++ f.params.mapIdx formal
    for a in f.params, i in [:f.params.size] do
      if a.ty matches .fp _ then args := args.push s!"i1 %computed{i}"
    if f.results[0]! matches .fp _ then args := args.push "ptr %outFlag"
    ir := s!"define internal i32 {f.name}({joined args}) \"llvos.compute\" " ++ "{\nstart:\n"
  return ir ++ scratch p

private def emitCalc (p : Program) (d : Nat) (e : Expr) (native : Bool)
    (flags : Array String := #[]) : String := Id.run do
  match e with
  | .pureOp op =>
    let mut ir := ""
    if !flags.isEmpty then
      if let .fpSelect _ c x y := op then
        ir := s!"  %computed{d} = select i1 {c.llvm}, i1 {origin flags x}, i1 {origin flags y}\n"
      if op.ty matches .fp _ then return ir ++ s!"  %v{d} = {op.llvm}\n"
    if let .binary k b _ y := op then
      if native && [.shl, .ashr, .lshr].contains k then
        ir := s!"  %safe{d} = icmp ult i{b} {y.llvm}, {b}\n" ++
          guardIR s!"shift{d}" s!"%safe{d}" (toString Fault.shift.code)
    return ir ++ op.emit d
  | .intToFP signed b t x =>
    let op := if signed then "sitofp" else "uitofp"
    if native then return s!"  %v{d} = {op} i{b} {x.llvm} to {t.llvm}\n"
    return SSA.fpResult d t s!"{op} i{b} {x.llvm} to {t.llvm}"
  | .division signed rem b x y =>
    let op := (if signed then "s" else "u") ++ (if rem then "rem" else "div")
    let mut ir := ""
    if native then
      ir := s!"  %nz{d} = icmp ne i{b} {y.llvm}, 0\n"
      if signed then
        ir := ir ++ s!"  %nmin{d} = icmp ne i{b} {x.llvm}, {SSA.signBit b}\n" ++
          s!"  %nneg{d} = icmp ne i{b} {y.llvm}, -1\n  %fits{d} = or i1 %nmin{d}, %nneg{d}\n" ++
          s!"  %safe{d} = and i1 %nz{d}, %fits{d}\n"
      ir := ir ++ guardIR s!"div{d}" (if signed then s!"%safe{d}" else s!"%nz{d}") (toString Fault.division.code)
    return ir ++ s!"  %v{d} = {op} i{b} {x.llvm}, {y.llvm}\n"
  | .call fn ty args =>
    let name := p.functions[fn]!.name
    let xs := args.map typed
    if !native then return s!"  %v{d} = call {ty} {name}({joined xs})\n"
    let mut actual := #["ptr %budget", "ptr %scratch"] ++ xs
    for (t, x) in args do
      if t matches .fp _ then actual := actual.push s!"i1 {origin flags x}"
    if ty matches .fp _ then actual := actual.push "ptr %scratchFlag"
    let mut ir := s!"  %call{d} = call i32 {name}({joined actual})\n  %ok{d} = icmp eq i32 %call{d}, 0\n" ++
      guardIR s!"call{d}" s!"%ok{d}" s!"%call{d}"
    if let .fp t := ty then
      ir := ir ++ s!"  %computed{d} = load i1, ptr %scratchFlag\n"
      if flags.isEmpty then
        return ir ++ s!"  %raw{d} = load {ty}, ptr %scratch\n" ++
          SSA.normalizeFP (toString d) t s!"%raw{d}" s!"%v{d}" s!"%computed{d}"
    return ir ++ s!"  %v{d} = load {ty}, ptr %scratch\n"

private def nativeAction (p : Program) (b : Specialization) (site : String) (a : Action) : String := Id.run do
  let mut ir := ""
  match a with
  | .alloc d t n x =>
    let (conv, init) := pack s!"init{d}" t x
    ir := conv ++ s!"  %h{d} = call ptr %alloc(i64 {b.processes}, i64 {b.rank}, i64 {b.size}, " ++
      s!"i64 {n.llvm}, i64 {init}, i64 {typeTag t}, ptr %ctx)\n"
  | .split l r x k =>
    ir := s!"  %h{l} = call ptr %split(ptr %ctx, ptr %h{x}, i64 {k.llvm}, ptr %second)\n" ++
      s!"  %h{r} = load ptr, ptr %second\n"
  | .merge d l r => ir := s!"  %h{d} = call ptr %merge(ptr %ctx, ptr %h{l}, ptr %h{r})\n"
  | .launch d k args =>
    for arg in args, i in [:args.size] do
      let name := s!"{d}_{i}"
      let (setup, scalar, handle, mode) := match arg with
        | .slice id _ access => ("", "0", s!"%h{id}", access)
        | .scalar ty v =>
          let (code, x) := pack ("pack" ++ name) ty v
          (code, x, "null", Access.scalar)
      let read := b.reads[k]![i]!
      ir := ir ++ put "reads" "i8" i ("read" ++ name) (toString read.code)
      -- Reinitialize per launch, including when the previous invocation
      -- used a local chunk but this one needs the whole snapshot.
      if read == .index then ir := ir ++ put "args" "i64" (args.size + i) ("offset" ++ name) "0"
      ir := ir ++ setup ++ put "args" "i64" i ("s" ++ name) scalar ++
        put "handles" "ptr" i ("a" ++ name) handle ++
        put "modes" "i64" i ("m" ++ name) (toString mode.code)
    ir := ir ++ s!"  %h{d} = call ptr %launch(ptr %ctx, ptr {p.kernels[k]!.name}, i64 {k}, " ++
      s!"i64 {args.size}, ptr %handles, ptr %args, ptr %modes, ptr %reads)\n"
  | .wait t => ir := s!"  call void %wait(ptr %ctx, ptr %h{t})\n"
  | .release x => ir := s!"  call void %release(ptr %ctx, ptr %h{x})\n"
  | .load d ty x n =>
    ir := s!"  %word{d} = call i64 %load(ptr %ctx, ptr %h{x}, i64 {n.llvm})\n" ++ unpack d ty s!"%word{d}"
  | .calc .. | .intrinsic .. => unreachable!
  return ir ++ s!"  %status{site} = call i32 %status(ptr %ctx)\n  %ready{site} = icmp eq i32 %status{site}, 0\n" ++
    guardIR site s!"%ready{site}" "-1"

private def nativeReturn (kind : Kind) (results : Array (Ty × Value)) (block : Nat)
    (flags : Array String) : String := Id.run do
  let mut ir := ""
  for (ty, x) in results, i in [:results.size] do
    let mut operand := val ty x
    if kind == .helper then
      ir := ir ++ s!"  store {ty} {operand}, ptr %out\n"
      if ty matches .fp _ then ir := ir ++ s!"  store i1 {origin flags x}, ptr %outFlag\n"
    else
      let name := s!"{block}_{i}"
      if let .fp t := ty then
        let flag := origin flags x
        if flag != "false" then
          let dst := s!"%normalized{name}"
          ir := ir ++ SSA.normalizeFP ("result" ++ name) t operand dst flag
          operand := dst
      let (conv, v) := packOperand ("result" ++ name) ty operand
      ir := ir ++ conv ++ put "out" "i64" i ("out" ++ name) v
  return ir ++ "  ret i32 0\n"

-- Each slot is an eight-byte cell. Load and store the actual LLVM type
-- so narrow integers, floating payloads and pointers cross intact.
private def frameIO (slots : Array Outline.Slot) (name : String) (read : Bool) : String := Id.run do
  let mut ir := ""
  for s in slots, i in [:slots.size] do
    let (ty, reg) := match s with
      | .value d t => (toString t, s!"%v{d}")
      | .handle d => ("ptr", s!"%h{d}")
    let addr := s!"%frame.{name}.{i}"
    ir := ir ++ s!"  {addr} = getelementptr i64, ptr %frame, i64 {i}\n"
    ir := ir ++ if read then s!"  {reg} = load {ty}, ptr {addr}\n"
      else s!"  store {ty} {reg}, ptr {addr}\n"
  return ir

private def emitPart (p : Program) (b : Specialization) (part : Outline.Part) (id : String) :
    String × String := Id.run do
  let args := "ptr %ctx, ptr %ops, ptr %frame, ptr %budget"
  let sym := "@llvos.part." ++ id
  let mut body := s!"define internal i32 {sym}({args}) noinline " ++ "{\nstart:\n" ++
    entryStorage p ++ scratch p ++ frameIO part.inputs "in" true
  for a in part.body, j in [:part.body.size] do
    body := body ++ match a with
      | .calc d e => emitCalc p d e true
      | .intrinsic d fn => Builtin.emit d fn true #[]
      | _ => nativeAction p b (toString j) a
  body := body ++ frameIO part.outputs "out" false ++ "  ret i32 0\n}\n"
  -- The callee can return either a scalar fault or a runtime failure.
  -- Test that status before touching any outputs or entering another part.
  let code := s!"%part.{id}"
  let call := frameIO part.inputs (id ++ ".in") false ++
    s!"  {code} = call i32 {sym}({args})\n  %ok.{id} = icmp eq i32 {code}, 0\n" ++
    guardIR ("part." ++ id) ("%ok." ++ id) code ++ frameIO part.outputs (id ++ ".out") true
  return (body, call)

private def emitFunction (p : Program) (kind : Kind) (f : Function) (binding : Option Specialization)
    (reads : Array ABI.Read := #[]) :
    String := Id.run do
  let (plan, width) := if binding.isSome && kind == .entry then Outline.plan f else (#[], 0)
  let flags := if binding.isSome && kind != .entry then origins kind f else #[]
  let mut helpers := ""
  let mut ir := match binding with
    | none => sourceHeader p kind f
    | some b => nativeHeader p b.toBinding kind f reads
  if width > 0 then ir := ir ++ s!"  %frame = alloca i64, i64 {width}\n"
  ir := ir ++ "  br label %b0\n"
  for block in f.blocks, i in [:f.blocks.size] do
    ir := ir ++ s!"b{i}:\n"
    -- Give each original CFG edge a stable predecessor label even when
    -- safety checks split a block or a helper is inlined by LLVM.
    for phi in block.phis do
      ir := ir ++ phi.llvm (fun j => s!"edge{j}")
      if !flags.isEmpty && (phi.ty matches .fp _) then
        let inputs := phi.inputs.map fun (j, x) => s!"[ {origin flags x}, %edge{j} ]"
        ir := ir ++ s!"  %computed{phi.dst} = phi i1 {joined inputs}\n"
    for m in block.moves do
      let incoming := m.inputs.map fun (j, x) => s!"[ %h{x}, %edge{j} ]"
      ir := ir ++ s!"  %h{m.dst} = phi ptr {String.intercalate ", " incoming}\n"
    if binding.isSome then
      if kind == .entry then ir := ir ++ s!"  call void %visit(ptr %ctx, i64 {i})\n"
      else ir := ir ++ tick i
    let parts := plan[i]?.getD #[]
    if let some b := binding then
      for part in parts, j in [:parts.size] do
        let (body, call) := emitPart p b part s!"{i}.{j}"
        helpers := helpers ++ body
        ir := ir ++ call
    let actions := if parts.isEmpty then block.body else #[]
    for a in actions, j in [:actions.size] do
      match a with
      | .calc dst e => ir := ir ++ emitCalc p dst e binding.isSome flags
      | .intrinsic d fn => ir := ir ++ Builtin.emit d fn binding.isSome flags
      | .load dst ty x n =>
        if binding.isSome && kind == .kernel then
          -- Check the original index against the full slice. Only the
          -- final address calculation is relative to the current view.
          let offset := if reads[x]! == .index then s!"%local{x}" else n.llvm
          ir := ir ++ s!"  %inside{dst} = icmp ult i64 {n.llvm}, %v{x}\n" ++
            guardIR s!"read{dst}" s!"%inside{dst}" (toString Fault.bounds.code) ++
            s!"  %element{dst} = getelementptr {ty}, ptr %view{x}, i64 {offset}\n" ++
            s!"  %v{dst} = load {ty}, ptr %element{dst}, align 1\n"
          continue
        ir := ir ++ match binding with
          | some b => nativeAction p b s!"{i}_{j}" a
          | none => sourceAction p a
      | _ =>
        ir := ir ++ match binding with
          | some b => nativeAction p b s!"{i}_{j}" a
          | none => sourceAction p a
    if block.exit matches .ret then
      ir := ir ++ if binding.isSome then nativeReturn kind block.returns i flags else sourceReturn block.returns i
    else
      ir := ir ++ s!"  br label %edge{i}\nedge{i}:\n" ++ block.exit.llvm (fun j => s!"b{j}")
  return helpers ++ ir ++ "}\n"

def emit (p : Program) (binding : Option Binding) : String := Id.run do
  let mut ir := if binding.isSome then "" else declarations
  let binding := binding.map fun b =>
    Specialization.mk b (p.kernels.map fun k => k.params.mapIdx fun i _ => k.readMode i)
  ir := ir ++ Builtin.declarations p binding.isSome
  for f in p.functions do ir := ir ++ emitFunction p .helper f binding
  for f in p.kernels, i in [:p.kernels.size] do
    let reads := (binding.map fun b => b.reads[i]!).getD #[]
    ir := ir ++ emitFunction p .kernel f binding reads
  return ir ++ emitFunction p .entry p.entry binding

end IR

def emit (p : Program) (binding : Option Binding := none) : String := IR.emit p binding

end LLVOS.LLO1
