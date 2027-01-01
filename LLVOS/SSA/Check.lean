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
    and every admitted block is reachable. Dead LLVM functions may still
    be present in the input module without becoming distributed workers. -/
def connected (g : Graph) : Bool :=
  !g.isEmpty && g.all (fun b => b.exit.targets.all fun j => 0 < j && j < g.size)

def edges (g : Graph) : List (Nat × Nat) :=
  g.toList.zipIdx.flatMap fun (b, i) => b.exit.targets.map (i, ·)

def addPred (a : Array (List Nat)) (edge : Nat × Nat) :=
  a.modify edge.2 (edge.1 :: ·)

def predecessors (g : Graph) :=
  (edges g).foldl addPred (Array.replicate g.size [])

def traversal (g : Graph) : Except Nat (Array Nat) := do
  let mut queue := #[0]
  let mut seen := (Array.replicate g.size false).set! 0 true
  for i in [:g.size] do
    let some here := queue[i]? | throw (seen.findIdx (· == false))
    for j in g[here]!.exit.targets do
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

def inferInputs (g : Graph) (inputs : Array ScalarType) : Except String Defs := do
  let mut defs : Defs := Array.replicate (registers g inputs.size) none
  for t in inputs, i in [:inputs.size] do defs ← define defs i (.ofScalar t) 0 0
  for b in g, i in [:g.size] do
    for p in b.phis do defs ← define defs p.dst p.ty i 0
    for (id, e) in b.body, k in [1:b.body.size+1] do defs ← define defs id e.ty i k
  return defs

def infer (g : Graph) (args : Nat) (input := ScalarType.i64) : Except String Defs :=
  inferInputs g (Array.replicate args input)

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

def legal (boot : Bool) : Expr → Bool
  | .binary op b _ y =>
    if op == .udiv || op == .urem then
      b == 64 && (match y with | .lit n => n != 0 | _ => false)
    else if op == .lshr || op == .ashr || op == .shl then
      match y with
      | .lit amount => amount.toNat < b
      | .reg .. => false
    else true
  | .cast op b d _ => if op == .trunc then d < b else b < d
  | .fp _ ty .. | .sqrt ty .. | .fcmp _ ty .. | .fpSelect ty .. => ty.isFloat
  | .fpCast src dst _ => dst.isFloat && src != dst
  | .fpExternal ty => boot && ty.isFloat
  | .external _ => boot
  | _ => true

def phiOK (g : Graph) (idx : Index) (defs : Defs) (i : Nat) (p : Phi) : Bool :=
  !p.inputs.isEmpty && (p.inputs.toList.map Prod.fst).mergeSort == idx.preds[i]!.mergeSort &&
    p.inputs.all fun (j, v) =>
      available defs idx j (g[j]!.body.size + 1) p.ty v &&
      (p.inputs.find? (·.1 == j)).map Prod.snd == some v

def phisOK (g : Graph) (idx : Index) (defs : Defs) : Bool :=
  g.toList.zipIdx.all fun (b, i) => b.phis.all (phiOK g idx defs i)

def operands (g : Graph) (idx : Index) (defs : Defs) (boot : Bool)
    (output := ScalarType.i64) : Except String Unit := do
  for b in g, i in [:g.size] do
    for (_, e) in b.body, k in [1:b.body.size+1] do
      unless legal boot e do
        let reason := match e with
          | .binary .udiv .. | .binary .urem .. => "division requires a nonzero i64 literal divisor"
          | .binary op bits _ (.reg _) => s!"{repr op} requires a literal shift count in 0..{bits-1}"
          | .binary op bits _ (.lit n) => s!"{repr op} shift count {n} is outside 0..{bits-1}"
          | .cast .. => "invalid cast"
          | .external .. | .fpExternal .. => "invalid external operation"
          | _ => "invalid floating-point operation"
        throw s!"{reason} in block {i}, instruction {k}"
      for (ty, v) in e.uses do use defs idx i k ty v
    for (ty, v) in b.exit.usesFor output do use defs idx i (b.body.size+1) ty v
    match b.exit with
    | .ret v => unless v.isNone == boot do throw s!"invalid return type in block {i}"
    | .switch bits _ _ cases =>
      let keys := cases.toList.map Prod.fst
      unless keys.Nodup && keys.all (· ≤ mask bits) do throw s!"invalid switch cases in block {i}"
    | _ => pure ()

/-- The same admission is used when decoding a saved graph. -/
def validateInputs (g : Graph) (boot : Bool) (inputs : Array ScalarType) (output : ScalarType) :
    Except String Index := do
  let idx ← index g
  let defs ← inferInputs g inputs
  unless phisOK g idx defs do throw "phi inputs must match predecessor edges, types and dominance"
  operands g idx defs boot output
  return idx

def validate (g : Graph) (boot := false) (input := ScalarType.i64) (output := ScalarType.i64) :
    Except String Index :=
  validateInputs g boot (Array.replicate (if boot then 3 else 1) input) output

end LLVOS.SSA
