module

public import LLVOS.Control.Check
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

public section

namespace LLVOS.Control

/-- Recover the straight-line image after graph admission. The block checker
    pairs each replicated read with the preceding integer broadcast. Its
    scalar can stand for the field in a spawn only while that field is live.
    No other scalar computation, local effect or control edge can be erased. -/
def Checked.straightLine? (p : Checked) : Option Program := do
  let c := p.code
  let #[block] := c.blocks | none
  let #[scalar] := c.scalar | none
  guard (c.choices.isEmpty && block.edges.isEmpty && scalar.phis.isEmpty &&
    scalar.exit == .ret none)
  let mut ops := #[]
  let mut replicas : Std.HashMap Nat Nat := {}
  let mut released : Std.HashSet Nat := {}
  for action in block.actions do
    match action with
    | .resource op =>
      if let .release id := op then released := released.insert id
      ops := ops.push op
    | .observe id => ops := ops.push (.print id)
    | .read id none =>
      let (reg, _) ← scalar.body[replicas.size]?
      replicas := replicas.insert reg id
    | .apply (.spawn ticket worker (.lit 0) target) (.reg reg) =>
      let id ← replicas[reg]?
      guard (!released.contains id)
      ops := ops.push (.spawn ticket worker (.field id) target)
    | _ => return ← none
  return ⟨c.layout, c.workers, ops, c.launch?⟩

end LLVOS.Control
