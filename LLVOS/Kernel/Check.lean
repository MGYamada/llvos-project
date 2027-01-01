module

public import LLVOS.Kernel.IR
public import LLVOS.SSA.Check

@[expose] public section

namespace LLVOS.SliceKernel

/-- Validation applies to the wire image too. Each effect must occupy
    exactly one typed external slot. Return operands are checked at the
    end of their own block, after the simultaneous phi definitions. -/
def check (k : SliceKernel) : Except String Unit := do
  unless !k.outputs.isEmpty do throw "slice kernel requires a write or add output"
  for p in k.params do
    if let some (rows, cols) := p.shape? then
      unless rows > 0 && cols > 0 && rows ≤ (2^60-1) / cols do
        throw "kernel shape must have positive dimensions and fewer than 2^60 elements"
  let idx ← SSA.index k.graph
  let defs ← SSA.inferInputs k.graph k.inputs
  unless SSA.phisOK k.graph idx defs do throw "invalid kernel phi types, dominance or predecessors"
  SSA.operands k.graph idx defs true
  unless k.results.size == k.graph.size do throw "incorrect kernel result table length"
  let mut effects := 0
  let mut exits := 0
  for b in k.graph, i in [:k.graph.size] do
    for (id, e) in b.body, j in [1:b.body.size+1] do
      unless e matches .external .. | .fpExternal .. do continue
      let some (dst, action) := k.effects[effects]? | throw "missing slice kernel effect"
      unless dst == id do throw "wrong slice kernel effect destination"
      let use := SSA.use defs idx i j (.int 64)
      match action with
      | .offset arg _ =>
        let some p := k.params[arg]? | throw "invalid offset argument"
        unless p.mode == .read && k.relative arg do
          throw "load.offset requires a read slice with only lane-relative accesses"
        unless e.ty == .ofScalar p.ty do throw "kernel load type mismatch"
      | .load arg offset | .load2D arg offset _ =>
        let some p := k.params[arg]? | throw "invalid kernel input slot"
        unless p.mode == .read || (p.mode == .inout && action == .load arg (.reg 0)) do
          throw "load requires read access or inout at %index"
        unless e.ty == .ofScalar p.ty do throw "kernel load type mismatch"
        use offset
        if let .load2D _ _ col := action then
          unless p.shape?.isSome do throw "two-dimensional load requires a shape on the read argument"
          use col
      | .udiv x y | .urem x y =>
        unless e.ty == .int 64 do throw "kernel division requires i64"
        use x
        use y
      effects := effects + 1
    let results := k.results[i]!
    if b.exit == .ret none then
      exits := exits + 1
      unless results.size == k.outputs.size do throw "each kernel return must supply every output once"
      for v in results, p in k.outputs do
        SSA.use defs idx i (b.body.size + 1) (.ofScalar p.ty) v
    else unless results.isEmpty do throw "kernel stores must immediately precede ret void"
  unless exits > 0 && effects == k.effects.size do throw "missing kernel return or unused effect"

end LLVOS.SliceKernel
