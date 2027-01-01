module

public import LLVOS.Checked
public import LLVOS.Control.Local

@[expose] public section

/-! Orchestration has two sorts of SSA values. A scalar register is
    reusable. A resource slot denotes an obligation, and a linear phi
    transfers its current dynamic identity along exactly one edge. -/

namespace LLVOS.Control
open Lean

structure Choice where
  owner : Nat
  /-- None means every other physical rank, including empty fibers. -/
  receivers : Option (Array Nat)
  deriving Inhabited, Repr, DecidableEq, FromJson, ToJson

def Choice.targets (c : Choice) (n : Nat) : Array Nat :=
  match c.receivers with
  | none => (Array.range n).filter (· != c.owner)
  | some ranks => ranks

def Choice.participates (c : Choice) (rank : Nat) : Bool :=
  rank == c.owner || c.receivers.all (·.contains rank)

def Choice.members (c : Choice) (n : Nat) : Array Nat :=
  #[c.owner] ++ c.targets n

def Choice.check (c : Choice) : Except String Unit := do
  if let some ranks := c.receivers then
    unless !ranks.isEmpty && !ranks.contains c.owner && ranks.toList.Nodup do
      throw "choice requires distinct receivers, excluding its owner"

/-- Scalar instructions have a single position in the SSA body. The
    corresponding effect fixes exactly where a runtime observation is
    allowed, relative to launches, waits, releases and other observations. -/
inductive Action where
  | resource (op : Op)
  /-- One scalar input to a launch, spawn or window addition. The
      template carries literal zero so the normal resource checker applies. -/
  | apply (op : Op) (arg : SSA.Value)
  | invoke (first : Nat) (kernel : SliceKernel) (args : Array SSA.Value)
  /-- The checked loan covers the whole slice. Only the concrete read
      interval is projected on a particular visit to this instruction. -/
  | readRange (site : Nat) (window : Window) (offset : SSA.Value) (count line : Nat)
  | scratch (op : Local.Op)
  | observe (field : Nat)
  | calc
  | read (field : Nat) (pid : Option Nat)
  | decide (choice : Nat) (value : SSA.Value)
  | receive (choice : Nat)
  deriving Inhabited, Repr, DecidableEq, FromJson, ToJson

def Action.op? : Action → Option Op
  | .resource op | .apply op _ => some op
  | .invoke id k args => some (.memory (.dispatch id k (Array.replicate args.size 0)))
  | .readRange id w .. => some (.memory (.borrow id w))
  | _ => none

def Action.scalar : Action → Bool
  | .scratch op => (op matches .load ..)
  | .invoke .. | .observe .. | .resource .. | .apply .. | .readRange .. => false
  | _ => true

def bindUniform (s : Stencil) (value : UInt64) : Option Stencil := do
  guard (s.uniform? == some 0)
  let args := s.args.map fun a => if a == .uniform 0 then .uniform value else a
  return { s with args }

def setArgument (op : Op) (value : UInt64) : Option Op :=
  match op with
  | .spawn i k (.lit 0) t => some (.spawn i k (.lit value) t)
  | .memory (.add id users (.lit 0)) => some (.memory (.add id users (.lit value)))
  | .memory (.launch i v k (some 0)) => some (.memory (.launch i v k (some value)))
  | .memory (.launch i v s none) => do
    return .memory (.launch i v (← bindUniform s value) none)
  | .memory (.stencil i v src s) => do
    return .memory (.stencil i v src (← bindUniform s value))
  | _ => none

/-- All occurrences of the uniform slot share one word. siteTypes also
    verifies the parameter types and the width of the encoded template. -/
def argumentType? (workers : Array Worker) (types : Array ScalarType) (op : Op) : Option ScalarType := do
  match op with
  | .memory (.add id ..) => types[id]?
  | .spawn _ k .. => return (← workers[k]?).input
  | .memory (.launch _ _ s (some _)) => return (← workers[s.worker]?).input
  | .memory (.launch _ _ s none) | .memory (.stencil _ _ _ s) =>
    let w ← workers[s.worker]?
    let i ← (s.inputs w).findIdx? (· matches .uniform _)
    w.params[i]?
  | _ => none

structure Edge where
  dest : Nat
  /-- Static slot at exit, canonical slot at successor entry. Simultaneous. -/
  moves : Array (Nat × Nat) := #[]
  /-- End of scope for unborrowed fields. No ticket is dropped implicitly. -/
  drops : Array Nat := #[]
  deriving Inhabited, Repr, DecidableEq, FromJson, ToJson

structure Block where
  actions : Array Action := #[]
  edges : Array Edge := #[]
  deriving Inhabited, Repr, DecidableEq, FromJson, ToJson

structure Code where
  layout : Layout
  workers : Array Worker
  choices : Array Choice
  scalar : SSA.Graph
  blocks : Array Block
  launch? : Option Launch := none
  deriving Repr, DecidableEq, FromJson, ToJson

def Code.ops (c : Code) (order : Array Nat) : Array Op :=
  order.flatMap fun i => c.blocks[i]!.actions.filterMap Action.op?

def Code.static (c : Code) (idx : SSA.Index) : Program :=
  ⟨c.layout, c.workers, c.ops idx.order, c.launch?⟩

def Code.usesShared (c : Code) : Bool :=
  c.blocks.any fun b => b.actions.any fun a => match a with
    | .resource (.memory (.alloc v)) => v.shared
    | _ => false

def Code.encode (c : Code) : String :=
  (Json.mkObj [("control", toJson c)]).compress

def Code.configure (c : Code) (placement limit disabled : Option String) : Except String Code := do
  let policy ← Launch.parse placement limit disabled
  return { c with launch? := if policy == {} then none else some policy }

def fresh : Op → Option Nat
  | .spawn i .. | .exchange i .. | .fieldAdd i .. | .fpField i ..
  | .reduce i .. | .fpReduce i .. | .reduceMax i .. | .broadcast i .. => some i
  | .memory op =>
    match op with
    | .alloc v => some v.region
    | .startRead i .. | .stencil i .. | .launch i .. | .borrow i .. | .lend i ..
    | .sum _ i | .maximum _ i | .shardSum _ i => some i
    | _ => none
  | _ => none

def argumentSite? (op : Op) : Option Nat :=
  match op with
  | .memory (.add id ..) | .memory (.dispatch id ..) => some id
  | _ => fresh op

/-- One slot mapping for all references, including implicit accumulation
    group identities, input reads, field arguments and launch destinations. -/
def rename (f : Nat → Nat) (op : Op) : Op :=
  let arg := fun a => match a with | Arg.field s => Arg.field (f s) | other => other
  let view := fun v : Slice => { v with region := f v.region }
  match op with
  | .spawn i k x t => .spawn (f i) k (arg x) t
  | .exchange i x d => .exchange (f i) (f x) d
  | .wait i t d => .wait (f i) t (d.map f)
  | .fieldAdd i a b => .fieldAdd (f i) (f a) (f b)
  | .fpField i a b ty op => .fpField (f i) (f a) (f b) ty op
  | .reduce i a => .reduce (f i) (f a)
  | .reduceMax i a ty => .reduceMax (f i) (f a) ty
  | .fpReduce i a ty => .fpReduce (f i) (f a) ty
  | .broadcast i a => .broadcast (f i) (f a)
  | .print i => .print (f i)
  | .release i => .release (f i)
  | .memory m => .memory <| match m with
    | .alloc v => .alloc (view v)
    | .startRead i v => .startRead (f i) (view v)
    | .launch i v k x => .launch (f i) (view v) k x
    | .stencil i v s k => .stencil (f i) (view v) (f s) k
    | .finishRead i r => .finishRead (f i) (f r)
    | .awaitTask i => .awaitTask (f i)
    | .borrow i w =>
      let right : Right := match w.right with
        | .accumulate id => .accumulate (f id)
        | r => r
      .borrow (f i) { w with view := view w.view, right }
    | .lend i w =>
      let right := match w.right with
        | .accumulate id => .accumulate (f id)
        | r => r
      .lend (f i) { w with view := view w.view, right }
    | .dispatch i k x => .dispatch (f i) k x
    | .reclaim i commit => .reclaim (f i) commit
    | .maximum i d => .maximum (f i) (f d)
    | .sum i d => .sum (f i) (f d)
    | .put i x => .put (f i) x
    | .add i u x => .add (f i) u (arg x)
    | .close i commit => .close (f i) commit
    | .free i => .free (f i)
    | .shardSum v i => .shardSum (view v) (f i)
    | .shardFill v i => .shardFill (view v) (f i)

end LLVOS.Control
