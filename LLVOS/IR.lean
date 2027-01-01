module

public import LLVOS.Memory
public import LLVOS.SSA
public import LLVOS.Kernel.IR
public import LLVOS.Floating
public import Lean.Data.Json.Parser
public import Lean.Data.Json.Printer
public import Lean.Data.Json.FromToJson.Basic

@[expose] public section

/-! The serializable LLO 1 fragment. Use Program.check before execution.
    Registers in executable LLVM IR use numeric indices allocated by the
    verifier. Source names may appear in separate, optional metadata. -/

namespace LLVOS

open Lean

inductive Count where
  | world | fixed (n : Nat)
  deriving DecidableEq, Repr, FromJson, ToJson

inductive Layout where
  | flat | ring (count : Count)
  | grid (rows cols : Nat) (periodicRows periodicCols : Bool)
  deriving DecidableEq, Repr, FromJson, ToJson

def Layout.size (layout : Layout) (world : Nat) : Nat :=
  match layout with
  | .flat | .ring .world => world
  | .ring (.fixed n) => n
  | .grid rows cols .. => rows * cols

inductive Target where
  | all | one (pid : Nat)
  deriving DecidableEq, Repr, FromJson, ToJson

def Target.includes : Target → Nat → Bool
  | .all, _ => true
  | .one i, j => i == j

def Target.count (t : Target) (m : Nat) := if t = .all then m else 1

inductive Direction where
  | prev | next
  | north | south | west | east
  deriving DecidableEq, Repr, FromJson, ToJson

def Direction.side : Direction → FinSystem.Side
  | .prev | .north | .west => .prev
  | .next | .south | .east => .next

def Direction.reverse : Direction → Direction
  | .prev => .next
  | .next => .prev
  | .north => .south
  | .south => .north
  | .west => .east
  | .east => .west

def Direction.code : Direction → Nat
  | .next => 0
  | .prev => 1
  | .north => 2
  | .south => 3
  | .west => 4
  | .east => 5

def Layout.directions : Layout → List Direction
  | .flat => []
  | .ring .. => [.next, .prev]
  | .grid .. => [.north, .south, .west, .east]

inductive Binary where
  | add | sub | mul | and | or | xor | lshr | eq | ult | udiv | urem
  deriving DecidableEq, Repr, FromJson, ToJson

inductive Operand where
  | reg (id : Nat)
  | lit (value : UInt64)
  deriving DecidableEq, Repr, FromJson, ToJson

inductive Calculation where
  | binary (op : Binary) (lhs rhs : Operand)
  | fp (op : FPOp) (ty : ScalarType) (lhs rhs : Operand)
  | sqrt (ty : ScalarType) (arg : Operand)
  | olt (ty : ScalarType) (lhs rhs : Operand)
  | cast (src dst : ScalarType) (arg : Operand)
  deriving DecidableEq, Repr

/-- Keep the original object shape for integer instructions. The checker
    compares archived images byte for byte, including worker bodies. -/
instance : ToJson Calculation where
  toJson
    | .binary op a b => Json.mkObj [("op", toJson op), ("lhs", toJson a), ("rhs", toJson b)]
    | .fp op t a b => Json.mkObj [("fp", toJson op), ("ty", toJson t),
        ("lhs", toJson a), ("rhs", toJson b)]
    | .sqrt t arg => Json.mkObj [("sqrt", toJson t), ("arg", toJson arg)]
    | .olt t a b => Json.mkObj [("olt", toJson t), ("lhs", toJson a), ("rhs", toJson b)]
    | .cast s t arg => Json.mkObj [("src", toJson s), ("dst", toJson t), ("arg", toJson arg)]

instance : FromJson Calculation where
  fromJson? j := do
    let fields ← j.getObj?
    match fields.contains "op", fields.contains "fp", fields.contains "arg" with
    | true, false, false =>
      return .binary (← j.getObjValAs? Binary "op")
        (← j.getObjValAs? Operand "lhs") (← j.getObjValAs? Operand "rhs")
    | false, true, false =>
      return .fp (← j.getObjValAs? FPOp "fp") (← j.getObjValAs? ScalarType "ty")
        (← j.getObjValAs? Operand "lhs") (← j.getObjValAs? Operand "rhs")
    | false, false, true =>
      if fields.contains "sqrt" then
        return .sqrt (← j.getObjValAs? ScalarType "sqrt") (← j.getObjValAs? Operand "arg")
      return .cast (← j.getObjValAs? ScalarType "src") (← j.getObjValAs? ScalarType "dst")
        (← j.getObjValAs? Operand "arg")
    | false, false, false =>
      return .olt (← j.getObjValAs? ScalarType "olt")
        (← j.getObjValAs? Operand "lhs") (← j.getObjValAs? Operand "rhs")
    | _, _, _ => throw "expected exactly one worker instruction"

/-- Exclude invalid LLVM shifts and zero divisors from both source
    and decoded workers before any worker can execute. -/
def Calculation.checkImmediate (step : Calculation) : Except String Unit := do
  if let .binary op _ rhs := step then
    if op == .udiv || op == .urem then
      unless (match rhs with | .lit n => n != 0 | _ => false) do
        throw "division requires a nonzero i64 literal divisor"
  if let .binary .lshr _ rhs := step then
    let .lit n := rhs | throw "lshr requires a literal shift count in 0..63"
    if n ≥ 64 then throw s!"lshr shift count {n} is outside 0..63"

structure Worker where
  body : Array Calculation
  result : Operand
  input : ScalarType
  output : ScalarType
  graph? : Option SSA.Graph := none
  /-- Only a bulk launch can supply additional parameters. -/
  extra : Array ScalarType := #[]
  deriving DecidableEq, Repr

def Worker.params (w : Worker) : Array ScalarType := #[w.input] ++ w.extra

/-- The legacy wire format numbers a comparison's i64 result directly.
    Use fresh high registers for the i1 predicates, preserving every
    operand number and the canonical bytes of the original worker. -/
def Operand.ssa : Operand → SSA.Value
  | .lit x => .lit x
  | .reg i => .reg i

def Calculation.ssa : Calculation → SSA.Expr
  | .binary op x y =>
    let binary := fun f => SSA.Expr.binary f 64 x.ssa y.ssa
    match op with
    | .eq => .cmp .eq 64 x.ssa y.ssa
    | .ult => .cmp .ult 64 x.ssa y.ssa
    | .add => binary .add
    | .sub => binary .sub
    | .mul => binary .mul
    | .and => binary .band
    | .or => binary .bor
    | .xor => binary .bxor
    | .udiv => binary .udiv
    | .urem => binary .urem
    | .lshr => binary .lshr
  | .fp op t x y => .fp op t x.ssa y.ssa
  | .olt t x y => .fcmp .olt t x.ssa y.ssa
  | .sqrt t x => .sqrt t x.ssa
  | .cast s t x => .fpCast s t x.ssa

def Worker.scalarGraph (w : Worker) : SSA.Graph := Id.run do
  if let some g := w.graph? then return g
  let mut body := #[]
  let mut temp := w.params.size + w.body.size
  for step in w.body, dst in [w.params.size:w.params.size+w.body.size] do
    let e := step.ssa
    if e matches .cmp .. | .fcmp .. then
      body := body.push (temp, e)
      body := body.push (dst, .cast .zext 1 64 (.reg temp))
      temp := temp + 1
    else body := body.push (dst, e)
  return #[⟨#[], body, .ret (some w.result.ssa)⟩]

def Worker.legacyPair (w : Worker) : Bool :=
  w.extra == #[w.input] && w.output == w.input

def SSA.Graph.usesFloat (g : SSA.Graph) : Bool :=
  g.any fun b =>
    b.phis.any (fun p => p.ty matches .fp ..) ||
    b.body.any fun (_, e) => e matches .fp .. | .sqrt .. | .fpCast .. | .fcmp .. | .fpSelect ..

def SSA.Graph.usesDivision (g : SSA.Graph) : Bool :=
  g.any fun b => b.body.any fun (_, e) => e matches .binary .udiv .. | .binary .urem ..

def Worker.usesSqrt (w : Worker) (t : ScalarType) : Bool :=
  w.body.any (fun c => match c with | .sqrt ty _ => ty == t | _ => false) ||
  w.graph?.any fun g => g.any fun b => b.body.any fun (_, e) =>
    match e with | .sqrt ty _ => ty == t | _ => false

/-- The runtime uses the same cutoff for range and stencil callbacks. -/
def Worker.inlineLimit : Nat := 32

/-- Process zero-indegree blocks. A jump to an earlier block in the
    printed order can be acyclic, and a cycle can have multiple entries. -/
def Worker.hasCycle (g : SSA.Graph) : Bool := Id.run do
  let mut pending := Array.replicate g.size 0
  for b in g do
    for j in b.exit.targets do
      if j ≥ g.size then return true
      pending := pending.modify j (· + 1)
  let mut ready := (Array.range g.size).filter fun i => pending[i]! == 0
  for i in [:g.size] do
    let some k := ready[i]? | return true
    for j in g[k]!.exit.targets do
      pending := pending.modify j (· - 1)
      if pending[j]! == 0 then ready := ready.push j
  return false

/-- Static size only bounds the work of an acyclic worker. Mark even
    small cycles as pooled so the MPI thread can continue making progress. -/
def Worker.cost (w : Worker) : Nat :=
  w.graph?.elim w.body.size fun g =>
    let size := SSA.registers g g.size
    if size ≤ inlineLimit && hasCycle g then inlineLimit + 1 else size

instance : ToJson Worker where
  toJson w :=
    let fields := [("body", toJson w.body), ("result", toJson w.result)]
    let fields := if w.legacyPair then ("center", toJson true) :: fields
      else if w.extra.isEmpty then fields else ("extra", toJson w.extra) :: fields
    let fields := w.graph?.elim fields fun g => ("graph", toJson g) :: fields
    if w.input == .i64 && w.output == .i64 then Json.mkObj fields
    else Json.mkObj (("input", toJson w.input) :: ("output", toJson w.output) :: fields)

instance : FromJson Worker where
  fromJson? j := do
    let fields ← j.getObj?
    let body ← j.getObjValAs? (Array Calculation) "body"
    let result ← j.getObjValAs? Operand "result"
    let center ← if fields.contains "center" then j.getObjValAs? Bool "center" else pure false
    let graph ← if fields.contains "graph" then some <$> j.getObjValAs? SSA.Graph "graph" else pure none
    let (input, output) ← if !fields.contains "input" && !fields.contains "output" then
        pure (ScalarType.i64, ScalarType.i64)
      else do pure (← j.getObjValAs? ScalarType "input", ← j.getObjValAs? ScalarType "output")
    let extra ← if fields.contains "extra" then j.getObjValAs? (Array ScalarType) "extra"
      else pure (if center then #[input] else #[])
    return ⟨body, result, input, output, graph, extra⟩

def Worker.identity : Worker := ⟨#[], .reg 0, .i64, .i64, none, #[]⟩
def Worker.square : Worker := ⟨#[.binary .mul (.reg 0) (.reg 0)], .reg 1, .i64, .i64, none, #[]⟩

inductive Arg where
  | rank | size | pid | nodes | lit (value : UInt64) | field (id : Nat)
  deriving DecidableEq, Repr, FromJson, ToJson

/-- The dynamic field case is loaded at the instruction that copies its value. -/
def Arg.scalar (r n pid m : Nat) : Arg → Option UInt64
  | .rank => some r.toUInt64
  | .size => some n.toUInt64
  | .pid => some pid.toUInt64
  | .nodes => some m.toUInt64
  | .lit v => some v
  | .field _ => none

/-- Each element occupies a 64-bit slot. Omitting the type for integer
    slices preserves the canonical bytes of earlier images. -/
structure Slice where
  region : Nat
  total : Nat
  first : Nat
  count : Nat
  shared : Bool
  element? : Option ScalarType := none
  deriving DecidableEq, Repr, FromJson, ToJson

def Slice.ty (v : Slice) : ScalarType := v.element?.getD .i64

def Slice.stop (x : Slice) := x.first + x.count
def Slice.bytes (x : Slice) : Memory.Range := ⟨8 * x.first, 8 * x.count⟩

-- The language supplies fresh epoch IDs to the shared loan calculus.
deriving instance FromJson, ToJson for CoTangent.Borrow
abbrev Right := CoTangent.Borrow Nat

inductive Route where
  | auto | messages | localOnly | rma | shared
  /-- Private loan held by a slice kernel. Never a user window route. -/
  | kernel
  deriving DecidableEq, Repr, FromJson, ToJson

structure Window where
  view : Slice
  user : Target
  right : Right
  route : Route
  deriving DecidableEq, Repr, FromJson, ToJson

def Window.checkMode (w : Window) : Except String Unit := do
  if w.user == .all && w.right.group?.isNone then throw "only additive windows accept 'on all'"
  if w.route == .rma && w.view.shared then throw "use ordinary storage for an RMA window"
  if w.route == .shared && !w.view.shared then throw "shared mapping requires alloc.shared"
  if w.right.group?.isSome && (w.route == .rma || w.route == .shared) then
    throw "add requires owner-side reduction"
  if w.route == .kernel then throw "kernel loan used as an ordinary window"

def Window.param (w : Window) : SliceParam :=
  let mode := match w.right with
    | .read => SliceMode.read
    | .write => SliceMode.write
    | .accumulate _ => SliceMode.add
  ⟨mode, w.view.ty, none⟩

/-- A stencil has at most one halo source. Each element argument uses
    another read loan, in argument order. The output can supply its own
    old word under the write loan. No other index of it is accessible. -/
inductive Element where
  | neighbors | left | right | element | output | index
  | literal (bits : UInt64)
  | uniform (value : UInt64)
  deriving Inhabited, DecidableEq, Repr, FromJson, ToJson

def Element.halo : Element → Bool
  | .neighbors | .left | .right => true
  | _ => false

structure Stencil where
  worker : Nat
  args : Array Element := #[]
  deriving Inhabited, DecidableEq, Repr

/-- The original unary and paired forms stored just the worker index. -/
def Stencil.inputs (s : Stencil) (w : Worker) : Array Element :=
  if !s.args.isEmpty then s.args
  else if w.legacyPair then #[.neighbors, .element]
  else #[.neighbors]

def Stencil.readCount (args : Array Element) : Nat :=
  (args.any Element.halo).toNat + args.count .element

def Stencil.uniform? (s : Stencil) : Option UInt64 :=
  s.args.findSome? fun a => match a with | .uniform v => some v | _ => none

instance : ToJson Stencil where
  toJson s := if s.args.isEmpty then toJson s.worker
    else Json.mkObj [("worker", toJson s.worker), ("args", toJson s.args)]

instance : FromJson Stencil where
  fromJson? j := do
    if let .ok k := fromJson? (α := Nat) j then return { worker := k }
    return ⟨← j.getObjValAs? Nat "worker", ← j.getObjValAs? (Array Element) "args"⟩

/-- Splits and merges are discharged by the verifier. Only the ranges
    used by executable operations survive in the image. -/
inductive MemoryOp where
  | alloc (view : Slice)
  | launch (ticket : Nat) (view : Slice) (worker : Stencil) (value : Option UInt64)
  | startRead (id : Nat) (view : Slice)
  | stencil (ticket : Nat) (dst : Slice) (source : Nat) (worker : Stencil)
  | finishRead (id region : Nat)
  | awaitTask (ticket : Nat)
  | borrow (id : Nat) (window : Window)
  | sum (id dest : Nat)
  | maximum (id dest : Nat)
  | put (id : Nat) (value : UInt64)
  | add (id : Nat) (contributors : Target) (value : Arg)
  | close (id : Nat) (commit : Bool)
  | free (region : Nat)
  | shardSum (view : Slice) (dest : Nat)
  | shardFill (view : Slice) (field : Nat)
  | lend (id : Nat) (window : Window)
  | dispatch (first : Nat) (kernel : SliceKernel) (uniform : Array UInt64)
  | reclaim (id : Nat) (commit : Bool)
  deriving DecidableEq, Repr, FromJson, ToJson

/-- Explicit argument vectors share one range-function generator. The empty
    launch descriptor keeps the original unary encoding and stride ABI. -/
def MemoryOp.rangeArgs? : MemoryOp → Option Stencil
  | .launch _ _ s _ => if s.args.isEmpty then none else some s
  | .stencil _ _ _ s => some s
  | _ => none

def MemoryOp.readDest? : MemoryOp → Option Nat
  | .sum _ dest | .maximum _ dest => some dest
  | _ => none

inductive Op where
  | spawn (ticket worker : Nat) (arg : Arg) (target : Target)
  | exchange (ticket src : Nat) (dir : Direction)
  | wait (ticket : Nat) (target : Target) (dest : Option Nat)
  | fieldAdd (dest left right : Nat)
  | fpField (dest left right : Nat) (ty : ScalarType) (op : FieldOp)
  | fpReduce (dest src : Nat) (ty : ScalarType)
  | reduceMax (dest src : Nat) (ty : ScalarType)
  | reduce (dest src : Nat)
  | broadcast (dest src : Nat)
  | print (field : Nat)
  | release (field : Nat)
  | memory (action : MemoryOp)
  deriving DecidableEq, Repr, FromJson, ToJson

/-- Launch-wide availability of CPU Window transports. Local views are
    always available. Shared allocation is separate from peer access. -/
structure WindowSupport where
  rma : Bool := true
  shared : Bool := true
  messages : Bool := true
  deriving DecidableEq, Repr, FromJson, ToJson

structure Launch where
  placement : Option (Array Nat) := none
  hostLimit : Option Nat := none
  windows : WindowSupport := {}
  /-- A realized CFG path may skip a shared allocation although the
      launcher already discovered the domains for all possible paths. -/
  discover? : Option Bool := none
  deriving DecidableEq, Repr, FromJson, ToJson

/-- String.toNat? also accepts separators. External decimal fields allow
    exactly one or more ASCII digits, matching the native byte limit. -/
def decimalNat? (s : String) : Option Nat :=
  if s.isEmpty || !s.all Char.isDigit then none else s.toNat?

def Launch.decimal (name s : String) (bound : Nat) : Except String Nat := do
  let some x := decimalNat? s | throw s!"invalid {name}"
  unless x < bound do throw s!"invalid {name}"
  return x

def Launch.parse (placement hostLimit disabled : Option String) : Except String Launch := do
  let placement ← placement.mapM fun s => do
    return (← (s.splitOn ",").mapM fun x => Launch.decimal "LLVOS_PLACEMENT" x 2147483647).toArray
  let hostLimit ← hostLimit.mapM fun s => Launch.decimal "LLVOS_HOST_LIMIT_BYTES" s (2^64)
  let mut windows : WindowSupport := {}
  if let some names := disabled then
    for name in names.splitOn "," do
      match name with
      | "rma" => windows := { windows with rma := false }
      | "shared" => windows := { windows with shared := false }
      | "messages" => windows := { windows with messages := false }
      | _ => throw "invalid LLVOS_WINDOW_DISABLE"
  return { placement, hostLimit, windows }

structure Program where
  layout : Layout
  workers : Array Worker
  ops : Array Op
  launch? : Option Launch := none
  deriving DecidableEq, Repr, FromJson, ToJson

/-- Raw structural JSON for tools. Executables use CheckedProgram.encode. -/
def Program.encode (p : Program) : String := (toJson p).compress

def Program.decode (text : String) : Except String Program :=
  Json.parse text >>= fromJson?

def Program.usesShared (p : Program) : Bool :=
  p.ops.any fun op => match op with
    | .memory (.alloc view) => view.shared
    | _ => false

def Program.policy (p : Program) : Launch := p.launch?.getD {}

def Program.needsDomains (p : Program) : Bool :=
  p.usesShared || p.policy.hostLimit.isSome || p.policy.discover?.getD false

/-- Return the same total PID lookup to the interpreter and protocol binder.
    Explicit tables must cover exactly the logical system, including PIDs
    that never spawn. Only values in `[0, m)` are used by the system. -/
def Program.checkLaunch (p : Program) (n : Nat) : Except String (Nat → Fin n) := do
  unless 0 < n && n ≤ 2147483647 do throw "MPI world size must be in 1..2147483647"
  let m := p.layout.size n
  unless 0 < m && m ≤ 2147483647 do throw "invalid logical process count"
  for op in p.ops do
    if let .spawn _ _ _ (.one pid) := op then
      if pid ≥ m then throw s!"logical process {pid} outside system of size {m}"
    if let .memory (.borrow _ w) := op then
      if let .one pid := w.user then
        if pid ≥ m then throw s!"window user {pid} outside system of size {m}"
  if hn : 0 < n then
    let defaultRank := fun i : Nat => (⟨i % n, Nat.mod_lt _ hn⟩ : Fin n)
    let some ranks := p.policy.placement | return defaultRank
    unless ranks.size == m do throw s!"LLVOS_PLACEMENT needs {m} ranks, got {ranks.size}"
    if h : ∀ r ∈ ranks, r < n then
      return fun i => if hi : i < ranks.size then
        ⟨ranks[i], h _ (Array.getElem_mem hi)⟩ else defaultRank i
    else throw s!"LLVOS_PLACEMENT rank outside MPI world of size {n}"
  else throw "empty world"

end LLVOS
