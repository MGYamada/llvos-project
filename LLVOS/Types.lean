module

public import LLVOS.IR
public import LLVOS.SSA.Check
public import LLVOS.Kernel.Check

public section

/-! The wire format stores untagged words. Check each operand in its use
    context and reconstruct a scalar type for every numeric site, independently
    of source names and of the resource checker. -/

namespace LLVOS
namespace Check

private def literal (ty : ScalarType) (bits : UInt64) : Except String Unit := do
  unless ty.valid bits do throw "nonzero upper bits in f32 literal"

private def requireType (expected actual : ScalarType) : Except String Unit := do
  unless actual == expected do throw s!"type mismatch: expected {expected}, got {actual}"

private def floating (ty : ScalarType) : Except String Unit := do
  unless ty.isFloat do throw s!"type mismatch: expected f32 or f64, got {ty}"

private def operand (regs : Array ScalarType) (ty : ScalarType) : Operand → Except String Unit
  | .lit bits => literal ty bits
  | .reg i => do
    let some actual := regs[i]? | throw s!"undefined worker register {i}"
    requireType ty actual

private def resultType (regs : Array ScalarType) (step : Calculation) : Except String ScalarType := do
  match step with
  | .binary _ lhs rhs =>
    operand regs .i64 lhs
    operand regs .i64 rhs
    step.checkImmediate
    return .i64
  | .sqrt ty arg =>
    floating ty
    operand regs ty arg
    return ty
  | .olt ty lhs rhs =>
    floating ty
    operand regs ty lhs
    operand regs ty rhs
    return .i64
  | .fp _ ty lhs rhs =>
    floating ty
    operand regs ty lhs
    operand regs ty rhs
    return ty
  | .cast src dst arg =>
    unless dst.isFloat && src != dst do throw s!"invalid cast from {src} to {dst}"
    operand regs src arg
    return dst

/-- Register zero is the parameter. Each calculation adds one register
    and can only refer to the already checked part of the worker. -/
def workerTypes (w : Worker) : Except String Unit := do
  if w.graph?.isSome then
    unless w.body.isEmpty && w.result == .reg 0 do
      throw "ambiguous worker graph or invalid signature"
  else
    -- Check legacy register numbers before introducing temporary predicates.
    let mut regs := w.params
    for step in w.body do
      let ty ← resultType regs step
      regs := regs.push ty
    operand regs w.output w.result
  discard <| SSA.validateInputs w.scalarGraph false w.params w.output

private def site (types : Array ScalarType) (id : Nat) : Except String ScalarType := do
  let some ty := types[id]? | throw s!"undefined site {id}"
  return ty

private def argType (types : Array ScalarType) (ty : ScalarType) : Arg → Except String Unit
  | .lit bits => literal ty bits
  | .field id => do requireType ty (← site types id)
  | .rank | .size | .pid | .nodes => requireType ty .i64

private def workerAt (p : Program) (id : Nat) : Except String Worker := do
  let some w := p.workers[id]? | throw s!"unknown worker {id}"
  return w

private def appendType (types : Array ScalarType) (id : Nat) (ty : ScalarType) :
    Except String (Array ScalarType) := do
  unless id == types.size do throw s!"expected fresh site {types.size}, got {id}"
  return types.push ty

private def checkArgs (types : Array ScalarType) (id : Nat) (v : Slice)
    (w : Worker) (s : Stencil) (source : Option Nat) : Except String Unit := do
  let args := s.inputs w
  unless args.size == w.params.size do throw "wrong number of stencil arguments"
  let mut read := (args.any Element.halo).toNat
  let mut uniform := none
  for arg in args, ty in w.params do
    match arg with
    | .neighbors | .left | .right =>
      let some src := source | throw "halo without input"
      requireType ty (← site types src)
      requireType v.ty ty
    | .element =>
      read := read + 1
      requireType ty (← site types (id - read))
    | .output => requireType v.ty ty
    | .index => pure ()
    | .literal value => literal ty value
    | .uniform value =>
      if let some expected := uniform then requireType expected ty
      uniform := some ty
      literal ty value
      unless s.uniform? == some value do throw "inconsistent uniform argument"

private def memoryTypes (p : Program) (types : Array ScalarType) (op : MemoryOp) :
    Except String (Array ScalarType) := do
  match op with
  | .alloc v =>
    if v.element? == some .i64 then throw "noncanonical i64 allocation"
    appendType types v.region v.ty
  | .launch id v s arg =>
    let w ← workerAt p s.worker
    requireType (← site types v.region) v.ty
    requireType v.ty w.output
    if s.args.isEmpty then
      unless w.extra.isEmpty do throw "multi-argument worker requires arguments"
      unless arg.isNone && w.input == .i64 do requireType v.ty w.input
      if let some value := arg then literal w.input value
    else
      unless arg.isNone && (s.args.size > 1 || s.args == #[.output]) &&
          Stencil.readCount s.args == 0 do
        throw "invalid input-free launch"
      checkArgs types id v w s none
    appendType types id v.ty
  | .startRead id v =>
    requireType (← site types v.region) v.ty
    appendType types id v.ty
  | .stencil id v src s =>
    let w ← workerAt p s.worker
    requireType (← site types v.region) v.ty
    requireType v.ty w.output
    checkArgs types id v w s (some src)
    appendType types id v.ty
  | .borrow id w =>
    requireType (← site types w.view.region) w.view.ty
    if w.view.ty.isFloat && w.right == .write then
      throw "floating windows require read or add access"
    appendType types id w.view.ty
  | .sum handle id | .maximum handle id => appendType types id (← site types handle)
  | .shardSum v id =>
    requireType .i64 (← site types v.region)
    requireType .i64 v.ty
    appendType types id .i64
  | .shardFill v field =>
    requireType .i64 (← site types v.region)
    requireType .i64 v.ty
    requireType .i64 (← site types field)
    return types
  | .add id _ value =>
    argType types (← site types id) value
    return types
  | .lend id w =>
    requireType (← site types w.view.region) w.view.ty
    appendType types id w.view.ty
  | .dispatch _ k scalar =>
    k.check
    unless k.uniform.size == scalar.size do throw "kernel scalar argument mismatch"
    for ty in k.uniform, x in scalar do literal ty x
    return types
  | .reclaim .. => return types
  | .finishRead .. | .awaitTask .. | .close .. | .put .. | .free .. => return types

private def siteStep (p : Program) (types : Array ScalarType) (op : Op) :
    Except String (Array ScalarType) := do
  match op with
  | .spawn ticket k arg _ =>
    let w ← workerAt p k
    unless w.extra.isEmpty do throw "multi-argument worker requires an element launch"
    argType types w.input arg
    appendType types ticket w.output
  | .broadcast ticket src | .exchange ticket src _ => appendType types ticket (← site types src)
  | .wait ticket _ dest =>
    let _ ← site types ticket
    if let some id := dest then
      unless id == ticket do throw "wait result must use its own ticket"
    return types
  | .fieldAdd dest a b =>
    requireType .i64 (← site types a)
    requireType .i64 (← site types b)
    appendType types dest .i64
  | .fpField dest a b ty _ =>
    floating ty
    requireType ty (← site types a)
    requireType ty (← site types b)
    appendType types dest ty
  | .reduce dest src =>
    requireType .i64 (← site types src)
    appendType types dest .i64
  | .reduceMax dest src ty =>
    requireType ty (← site types src)
    appendType types dest ty
  | .fpReduce dest src ty =>
    floating ty
    requireType ty (← site types src)
    appendType types dest ty
  | .print id | .release id =>
    let _ ← site types id
    return types
  | .memory action => memoryTypes p types action

end Check

/-- A ticket reserves its result site at issue. A wait publishes at exactly
    that site, so reverse waits cannot reorder or change the result types.
    Liveness and membership are checked by Check.run. -/
def Program.siteTypes (p : Program) : Except String (Array ScalarType) := do
  let mut types := #[]
  for op in p.ops, i in [:p.ops.size] do
    types ← (Check.siteStep p types op).mapError fun reason => s!"operation {i}: {reason}"
  return types

end LLVOS
