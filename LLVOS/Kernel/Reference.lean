module

public import LLVOS.Kernel.Check

public section

namespace LLVOS.SliceKernel

private def evaluate (k : SliceKernel) (values : Array (Array UInt64)) (regs : Array UInt64) :
    KernelEffect → Except String UInt64
  | .offset arg right => do
    let i := regs[0]!.toNat
    if !right && i == 0 then return 0
    return values[arg]![if right then i+1 else i-1]?.getD 0
  | .load arg index => do
    let offset := (index.read regs).toNat
    let some xs := values[arg]? | throw "unknown slice argument"
    let some x := xs[offset]? |
      throw s!"argument {arg+1}: index {offset} outside slice of length {xs.size}"
    return x
  | .load2D arg row col => do
    let some (rows, cols) := k.params[arg]!.shape? | throw "missing kernel shape"
    let r := (row.read regs).toNat
    let c := (col.read regs).toNat
    if r ≥ rows then throw s!"argument {arg+1}: row {r} outside slice shape"
    if c ≥ cols then throw s!"argument {arg+1}: column {c} outside slice shape"
    let some x := values[arg]![r * cols + c]? | throw "inconsistent kernel shape"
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
        | some action => evaluate k values regs action
        | none => pure (e.eval regs)
      regs := regs.set! dst value
    if let some next := block.exit.next regs then
      pred := pc
      pc := next
    else return k.results[pc]!.map (·.read regs)
  throw "kernel block visit limit exceeded"

/-- Independent logical semantics. Inputs have already been clipped to
    their own views. All lanes finish before any output is made visible. -/
def run (k : SliceKernel) (values : Array (Array UInt64)) (sizes bases : Array Nat)
    (uniform : Array UInt64) : Except String (Array (Array UInt64)) := do
  let some first := k.params.findIdx? (·.mode != .read) | throw "missing kernel output"
  for p in k.params, n in sizes, i in [:sizes.size] do
    unless p.fits n do throw s!"argument {i+1}: length {n} incompatible with slice shape"
  let width := sizes[first]!
  let size := SSA.registers k.graph k.inputs.size
  let mut effects := Array.replicate size none
  for (dst, action) in k.effects do effects := effects.set! dst (some action)
  let mut init := Array.replicate size (0 : UInt64)
  for n in sizes, j in [:sizes.size] do init := init.set! (j+1) n.toUInt64
  for n in bases, j in [:sizes.size] do init := init.set! (sizes.size+j+1) n.toUInt64
  for x in uniform, j in [:uniform.size] do init := init.set! (2*sizes.size+1+j) x
  let mut results := Array.replicate k.outputs.size #[]
  for i in [:width] do
    let words ← (lane k effects values init i).mapError fun why => s!"kernel lane {i}: {why}"
    for x in words, j in [:words.size] do results := results.modify j (·.push x)
  return results

end LLVOS.SliceKernel
