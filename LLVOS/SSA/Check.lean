module

public import LLVOS.SSA

@[expose] public section

namespace LLVOS.SSA

structure Index where
  preds : Array (List Nat)
  /-- Bit i in row j means block i dominates block j. -/
  dom : Array Nat
  order : Array Nat

def Index.dominates (idx : Index) (i j : Nat) : Bool := idx.dom[j]!.testBit i

/-- Check the complete edge set before indexing it. Entry has no predecessor,
    and traversal checks reachability before constructing the index. -/
def connected (g : Graph) : Bool :=
  !g.isEmpty && g.all (fun b => b.targets.all fun j => 0 < j && j < g.size)

def edges (g : Graph) : List (Nat × Nat) :=
  g.toList.zipIdx.flatMap fun (b, i) => b.targets.map (i, ·)

def addPred (a : Array (List Nat)) (edge : Nat × Nat) :=
  a.modify edge.2 (edge.1 :: ·)

def predecessors (g : Graph) :=
  (edges g).foldl addPred (Array.replicate g.size [])

def traversal (g : Graph) : Except Nat (Array Nat) := do
  let mut queue := #[0]
  let mut seen := (Array.replicate g.size false).set! 0 true
  for i in [:g.size] do
    let some here := queue[i]? | throw (seen.findIdx (· == false))
    for j in g[here]!.targets do
      if !seen[j]! then
        seen := seen.set! j true
        queue := queue.push j
  return queue

def dominance (g : Graph) (preds : Array (List Nat)) : Except String (Array Nat × Array Nat) := do
  let queue ← (traversal g).mapError (fun _ => "unreachable basic block in distributed code")
  let all := 2^g.size - 1
  let mut dom := (Array.replicate g.size all).set! 0 1
  -- The descending intersection stabilizes after paths of length |V|-1.
  for _ in [:g.size] do
    let mut changed := false
    for i in queue do
      if i == 0 then continue
      let row := (preds[i]!.foldl (fun d j => d &&& dom[j]!) all) ||| (1 <<< i)
      if dom[i]! != row then
        dom := dom.set! i row
        changed := true
    if !changed then return (dom, queue)
  throw "dominance computation failed to converge"

def index (g : Graph) : Except String Index := do
  unless connected g do throw "missing block or illegal branch to entry"
  let preds := predecessors g
  let (dom, order) ← dominance g preds
  return ⟨preds, dom, order⟩

structure Definition where
  ty : Ty
  block : Nat
  position : Nat
  deriving Inhabited

abbrev Defs := Array (Option Definition)

def define (defs : Defs) (id : Nat) (ty : Ty) (block position : Nat) : Except String Defs := do
  match ty with
  | .int bits => unless validWidth bits do throw s!"invalid integer width {bits}"
  | .fp t => unless t.isFloat do throw "invalid floating-point format"
  unless defs[id]? matches some none do throw s!"duplicate or invalid register {id}"
  return defs.set! id (some ⟨ty, block, position⟩)

def available (defs : Defs) (idx : Index) (block pos : Nat) (ty : Ty) : Value → Bool
  | .lit v => match ty with
    | .int bits => validWidth bits && v ≤ mask bits
    | .fp t => t.isFloat && t.valid v
  | .reg i =>
    match defs[i]?.join with
    | none => false
    | some d => d.ty == ty &&
        (if d.block == block then d.position < pos else idx.dominates d.block block)

def use (defs : Defs) (idx : Index) (block pos : Nat) (ty : Ty) (v : Value) :
    Except String Unit := do
  unless available defs idx block pos ty v do
    throw s!"invalid {ty} operand {repr v} in block {block} (type or dominance)"

def legal : Expr → Bool
  | .cast op b d _ => if op == .trunc then d < b else b < d
  | .fp _ ty .. | .sqrt ty .. | .fcmp _ ty .. | .fpSelect ty .. => ty.isFloat
  | .fpCast src dst _ => dst.isFloat && src != dst
  | _ => true

def matchesPreds (idx : Index) (i : Nat) (preds : List Nat) : Bool :=
  !preds.isEmpty && preds.mergeSort == idx.preds[i]!.mergeSort

/-- A switch can have multiple edges to a block. All edges from the same
    predecessor must agree with the input selected by enter. -/
def phiAvailable (defs : Defs) (idx : Index) (endPos : Nat → Nat) (p : Phi) : Bool :=
  p.inputs.all fun (j, v) =>
    available defs idx j (endPos j) p.ty v &&
    (p.inputs.find? (·.1 == j)).map Prod.snd == some v

end LLVOS.SSA
