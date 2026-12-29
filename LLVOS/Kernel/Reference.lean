module

public import LLVOS.Kernel.Check

public section

namespace LLVOS.SliceKernel

private def evaluate (values : Array (Array UInt64)) (regs : Array UInt64) :
    KernelEffect → Except String UInt64
  | .load arg index => do
    let offset := (index.read regs).toNat
    let some xs := values[arg]? | throw "unknown slice argument"
    let some x := xs[offset]? |
      throw s!"argument {arg+1}: index {offset} outside slice of length {xs.size}"
    return x
  | .udiv x y => do
    let d := y.read regs
    if d == 0 then throw "division by zero"
    return x.read regs / d
  | .urem x y => do
    let d := y.read regs
    if d == 0 then throw "division by zero"
    return x.read regs % d

private def lane (k : SliceKernel) (effects : Array (Option KernelEffect))
    (values : Array (Array UInt64)) (init : Array UInt64) (i : Nat) :
    Except String (Array UInt64) := do
  let mut regs := init.set! 0 i.toUInt64
  let mut pc := 0
  let mut pred := 0
  for _ in [:fuel] do
    let block := k.graph[pc]!
    regs ← SSA.enter block.phis pred regs
    for (dst, e) in block.body do
      let value ← match effects[dst]! with
        | some action => evaluate values regs action
        | none => pure (e.eval regs)
      regs := regs.set! dst value
    if let some next := block.exit.next regs then
      pred := pc
      pc := next
    else return k.results[pc]!.map (·.read regs)
  throw "kernel block visit limit exceeded"

/-- Independent logical semantics. Inputs have already been clipped to
    their own views. All lanes finish before any output is made visible. -/
def run (k : SliceKernel) (values : Array (Array UInt64)) (sizes : Array Nat)
    (uniform : Option UInt64) : Except String (Array (Array UInt64)) := do
  let some first := k.params.findIdx? (·.mode != .read) | throw "missing kernel output"
  let width := sizes[first]!
  let size := SSA.registers k.graph k.inputs.size
  let mut effects := Array.replicate size none
  for (dst, action) in k.effects do effects := effects.set! dst (some action)
  let mut init := Array.replicate size (0 : UInt64)
  for n in sizes, j in [:sizes.size] do init := init.set! (j+1) n.toUInt64
  if let some x := uniform then init := init.set! (sizes.size+1) x
  let mut results := Array.replicate k.outputs.size #[]
  for i in [:width] do
    let words ← (lane k effects values init i).mapError fun why => s!"kernel lane {i}: {why}"
    for x in words, j in [:words.size] do results := results.modify j (·.push x)
  return results

end LLVOS.SliceKernel
