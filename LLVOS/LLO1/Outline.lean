module

public import LLVOS.LLO1.Program
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

public section

namespace LLVOS.LLO1.Outline
open SSA (Ty Value)

-- Every runtime action adds a guard and two LLVM blocks. Keep the
-- optimizer's CFG small without introducing new user-visible visits.
def partSize := 256

/-- A slice formal has both a handle and a scalar length with the same
    register number. They occupy distinct live-in slots. -/
inductive Slot where
  | value (id : Nat) (ty : Ty)
  | handle (id : Nat)
  deriving Inhabited

def Slot.key : Slot → Nat
  | .value id _ => 2 * id
  | .handle id => 2 * id + 1

private def scalar : Ty × Value → Option Slot
  | (t, .reg i) => some (.value i t)
  | _ => none

private def reads (a : Action) : List Slot :=
  (a.uses.filterMap scalar) ++ match a with
    | .load _ _ x _ | .split _ _ x _ | .wait x | .release x => [.handle x]
    | .merge _ x y => [.handle x, .handle y]
    | .launch _ _ args => args.toList.filterMap fun arg => match arg with
      | .slice x .. => some (.handle x)
      | _ => none
    | _ => []

private def writes : Action → List Slot
  | .calc d e => [.value d e.ty]
  | .intrinsic d fn => (fn.results.mapIdx fun i t => Slot.value (d+i) t).toList
  | .load d t .. => [.value d t]
  | .alloc d .. | .merge d .. | .launch d .. => [.handle d]
  | .split l r .. => [.handle l, .handle r]
  | _ => []

structure Part where
  body : Array Action
  inputs : Array Slot
  outputs : Array Slot

-- Count uses once for the whole function. In particular a value may
-- escape only on a back edge through a scalar, region or ticket phi.
private def useCounts (f : Function) : Array Nat := Id.run do
  let mut uses := Array.replicate (2 * f.slots) 0
  let add := fun (u : Array Nat) (s : Slot) => u.modify s.key (· + 1)
  for b in f.blocks do
    for phi in b.phis do
      for (_, x) in phi.inputs do
        if let .reg i := x then uses := add uses (.value i phi.ty)
    for m in b.moves do
      for (_, i) in m.inputs do uses := add uses (.handle i)
    for a in b.body do uses := (reads a).foldl add uses
    for s in (b.exit.uses ++ b.returns.toList).filterMap scalar do uses := add uses s
  return uses

private def part (total : Array Nat) (body : Array Action) : Part := Id.run do
  let mut inputs := #[]
  let mut defs := #[]
  let mut defined : Std.HashSet Nat := {}
  let mut counts : Std.HashMap Nat Nat := {}
  for a in body do
    for s in reads a do
      if !defined.contains s.key && !counts.contains s.key then inputs := inputs.push s
      counts := counts.insert s.key (counts.getD s.key 0 + 1)
    for s in writes a do
      defs := defs.push s
      defined := defined.insert s.key
  let outputs := defs.filter fun s => counts.getD s.key 0 < total[s.key]!
  return ⟨body, inputs, outputs⟩

/-- Leave short blocks inline. Keep every original join, branch, loop and
    return in the entry. A single scratch area can serve all parts. -/
def plan (f : Function) : Array (Array Part) × Nat := Id.run do
  unless f.blocks.any (·.body.size > partSize) do return (#[], 0)
  let total := useCounts f
  let mut blocks := #[]
  let mut width := 1
  for b in f.blocks do
    let mut parts := #[]
    if b.body.size > partSize then
      for start in [0:b.body.size:partSize] do
        let p := part total (b.body.extract start (start + partSize))
        width := max width (max p.inputs.size p.outputs.size)
        parts := parts.push p
    blocks := blocks.push parts
  return (blocks, width)

end LLVOS.LLO1.Outline
