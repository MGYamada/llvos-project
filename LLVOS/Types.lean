module

public import LLVOS.IR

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
    step.checkShift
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
  let mut regs := #[w.input]
  for step in w.body do
    let ty ← resultType regs step
    regs := regs.push ty
  operand regs w.output w.result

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

private def memoryTypes (p : Program) (types : Array ScalarType) (op : MemoryOp) :
    Except String (Array ScalarType) := do
  match op with
  | .launch id _ k _ | .stencil id _ _ k =>
    let w ← workerAt p k
    unless w.input == .i64 && w.output == .i64 do
      throw "memory worker must use i64 input and output"
    appendType types id .i64
  | .alloc v => appendType types v.region .i64
  | .startRead id _ | .borrow id _ | .sum _ id | .shardSum _ id => appendType types id .i64
  | .shardFill _ field =>
    requireType .i64 (← site types field)
    return types
  | .add _ _ value =>
    argType types .i64 value
    return types
  | .finishRead .. | .awaitTask .. | .close .. | .put .. | .free .. => return types

private def siteStep (p : Program) (types : Array ScalarType) (op : Op) :
    Except String (Array ScalarType) := do
  match op with
  | .spawn ticket k arg _ =>
    let w ← workerAt p k
    argType types w.input arg
    appendType types ticket w.output
  | .exchange ticket src _ => appendType types ticket (← site types src)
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
    Memory sites use i64. Liveness and membership are checked by Check.run. -/
def Program.siteTypes (p : Program) : Except String (Array ScalarType) := do
  let mut types := #[]
  for op in p.ops, i in [:p.ops.size] do
    types ← (Check.siteStep p types op).mapError fun reason => s!"operation {i}: {reason}"
  return types

end LLVOS
