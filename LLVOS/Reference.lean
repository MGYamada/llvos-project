module

public import LLVOS.Checked
public import LLVOS.Butterfly
public import LLVOS.Kernel.Reference
public import Std.Data.HashMap.Basic

public section

/-! Sequential semantics of a global program. Fields are indexed by logical
    PID. This model neither projects the program nor calls MPI or LLVM. -/

namespace LLVOS

private def expect (value : Option α) (message : String) : Except String α :=
  value.elim (.error message) .ok

/-- Normalize once per launch, outside the lane loop. -/
private def Worker.prepared (w : Worker) : Worker :=
  { w with graph? := some w.scalarGraph, body := #[], result := .reg 0 }

def Worker.evalArgs (worker : Worker) (args : Array UInt64) : Except String UInt64 := do
  unless args.size == worker.params.size do throw "wrong number of worker arguments"
  SSA.runArgs worker.scalarGraph args

def Worker.eval (worker : Worker) (x : UInt64) : Except String UInt64 :=
  worker.evalArgs #[x]

structure Output where
  rank : Nat
  pid : Nat
  site : Nat
  result : UInt64
  ty : ScalarType
  deriving DecidableEq, Repr

instance : ToString Output where
  toString x := s!"rank={x.rank} pid={x.pid} site={x.site} result={x.ty.format x.result}"

namespace Reference

structure Field where
  target : Target
  values : Array UInt64
  ty : ScalarType

abbrev Store := List (Nat × Field)

private def lookup (env : Store) (site : Nat) : Except String Field :=
  expect (env.lookup site) s!"missing field at site {site}"

private def argument (env : Store) (n m pid : Nat) (rank : Nat → Fin n) : Arg → Except String UInt64
  | .pid => .ok pid.toUInt64
  | .rank => .ok (rank pid).val.toUInt64
  | .size => .ok n.toUInt64
  | .nodes => .ok m.toUInt64
  | .lit x => .ok x
  | .field site => do
    let field ← lookup env site
    unless field.target.includes pid do throw s!"no value for PID {pid}"
    expect field.values[pid]? s!"missing PID {pid}"

private def outputs (n site : Nat) (rank : Nat → Fin n) (f : Field) : Array Output := Id.run do
  let mut out := #[]
  for i in [:f.values.size] do
    if f.target.includes i then out := out.push ⟨(rank i).val, i, site, f.values[i]!, f.ty⟩
  return out

/-- Integer partials may be combined immediately. Floating leaves stay
    in issue order, then PID order, until the window's visibility boundary. -/
structure Accumulation where
  integer : UInt64 := 0
  leaves : Array UInt64 := #[]

def Accumulation.append (a : Accumulation) (ty : ScalarType) (values : Array UInt64) : Accumulation :=
  if ty.isFloat then { a with leaves := a.leaves ++ values }
  else { a with integer := a.integer + CoTangent.pullbackCopy values.toList }

def Accumulation.delta (a : Accumulation) (ty : ScalarType) : UInt64 :=
  if ty.isFloat then (Butterfly.reduce (FieldOp.add.eval ty) a.leaves).getD 0 else a.integer

@[expose] def applyDelta (ty : ScalarType) (empty : Bool) (old delta : UInt64) : UInt64 :=
  if ty.isFloat then if empty then old else FieldOp.add.eval ty old delta
  else old + delta

structure Heap where
  reads : List (Nat × Nat) := []
  regions : List (Nat × Array UInt64) := []
  windows : List (Nat × (Window × Accumulation)) := []
  arguments : List (Nat × Window × Array UInt64) := []

private def Heap.region (h : Heap) (id : Nat) : Except String (Array UInt64) :=
  expect (h.regions.lookup id) s!"missing allocation {id}"

private def Heap.window (h : Heap) (id : Nat) : Except String (Window × Accumulation) :=
  expect (h.windows.lookup id) s!"missing window {id}"

private def Heap.update (h : Heap) (v : Slice) (f : Nat → UInt64 → Except String UInt64) :
    Except String Heap := do
  let mut xs ← h.region v.region
  let others := h.regions.eraseP (·.1 == v.region)
  for i in [v.first:v.stop] do xs := xs.set! i (← f i xs[i]!)
  return { h with regions := (v.region, xs) :: others }

/-- Intersect a logical PID's original shard with a named view. Splitting
    an owner never redistributes its data. An empty intersection has sum 0. -/
private def shardBounds (v : Slice) (m pid : Nat) : Nat × Nat :=
  let start := fun i => i * (v.total / m) + min i (v.total % m)
  (max v.first (start pid), min v.stop (start (pid + 1)))

/-- Use logical element order, independent of the window fragmentation.
    A singleton performs no arithmetic and preserves its exact bits. -/
def windowSum (v : Slice) (xs : Array UInt64) (isMax := false) : UInt64 := Id.run do
  if isMax then return (Butterfly.reduce (maxWord v.ty) (xs.extract v.first v.stop)).getD 0
  if v.ty.isFloat then
    return (Butterfly.reduce (FieldOp.add.eval v.ty) (xs.extract v.first v.stop)).getD 0
  let mut total := 0
  for i in [v.first:v.stop] do total := total + xs[i]!
  return total

private def Heap.applyRange (h : Heap) (ticket : Nat) (v : Slice) (source : Option Nat)
    (s : Stencil) (w : Worker) : Except String Heap := do
  let args := s.inputs w
  let params := w.params
  let halo := args.any Element.halo
  let xs ← match source with
    | some id => if halo then h.region id else pure #[]
    | none => pure #[]
  let mut localInputs := #[]
  for j in [:args.count .element] do
    let some id := h.reads.lookup (ticket-1-halo.toNat-j) | throw "missing bulk input"
    localInputs := localInputs.push (← h.region id)
  h.update v fun i old => do
    let left := if i == 0 then 0 else xs[i-1]?.getD 0
    let right := xs[i+1]?.getD 0
    let mut values := #[]
    let mut j := 0
    for a in args, t in params do
      let x ← match a with
        | .neighbors => pure (if t.isFloat then FPOp.add.eval t left right else left + right)
        | .left => pure left
        | .right => pure right
        | .output => pure old
        | .index => pure (if t.isFloat then castWord .i64 t i.toUInt64 else i.toUInt64)
        | .literal x | .uniform x => pure x
        | .element => do
          let x := localInputs[j]![i]!
          j := j+1
          pure x
      values := values.push x
    w.evalArgs values

private def Heap.execute (h : Heap) (p : Program) (n : Nat) (rank : Nat → Fin n) (env : Store) (op : MemoryOp) :
    Except String (Heap × Store) := do
  match op with
  | .alloc v =>
    return ({ h with regions := (v.region, Array.replicate v.total 0) :: h.regions }, env)
  | .launch ticket v s value =>
    let some w := p.workers[s.worker]? | throw s!"unknown worker {s.worker}"
    let w := w.prepared
    if s.args.isEmpty then
      return (← h.update v fun i _ =>
        let index := if w.input.isFloat then castWord .i64 w.input i.toUInt64 else i.toUInt64
        w.eval (value.getD index), env)
    return (← h.applyRange ticket v none s w, env)
  | .stencil ticket v source s =>
    let some w := p.workers[s.worker]? | throw s!"unknown worker {s.worker}"
    return (← h.applyRange ticket v (some source) s w.prepared, env)
  | .startRead id v => return ({ h with reads := (id, v.region) :: h.reads }, env)
  | .finishRead id _ => return ({ h with reads := h.reads.eraseP (·.1 == id) }, env)
  | .awaitTask _ => return (h, env)
  | .borrow id w => return ({ h with windows := (id, w, {}) :: h.windows }, env)
  | .lend id w =>
    let xs ← if w.right == .read then do
        let region ← h.region w.view.region
        pure (region.extract w.view.first w.view.stop)
      else pure #[]
    return ({h with arguments := (id, w, xs) :: h.arguments}, env)
  | .dispatch first k scalar =>
    let mut sizes := #[]
    let mut bases := #[]
    let mut inputs := #[]
    for i in [:k.params.size] do
      let (w, xs) ← expect (h.arguments.lookup (first+i)) "missing slice loan"
      sizes := sizes.push w.view.count
      bases := bases.push w.view.first
      if k.params[i]!.mode == .inout then
        let region ← h.region w.view.region
        inputs := inputs.push (region.extract w.view.first w.view.stop)
      else inputs := inputs.push xs
    let results ← k.run inputs sizes bases scalar
    let mut args := h.arguments
    let mut j := 0
    for p in k.params, i in [:k.params.size] do
      if p.mode == .read then continue
      let id := first+i
      let (w, _) ← expect (args.lookup id) "missing kernel output"
      args := (id, w, results[j]!) :: args.eraseP (·.1 == id)
      j := j+1
    return ({h with arguments := args}, env)
  | .reclaim id commit =>
    let (w, xs) ← expect (h.arguments.lookup id) "missing kernel argument"
    if !commit then return (h, env)
    let mut heap := h
    if let some group := w.right.group? then
      for (other, view, delta) in h.arguments.mergeSort (·.1 ≤ ·.1) do
        if view.right.group? == some group then
          heap ← heap.update view.view fun i old =>
            pure (applyDelta view.view.ty false old delta[i - view.view.first]!)
          heap := {heap with arguments := heap.arguments.eraseP (·.1 == other)}
    else
      if w.right == .write then
        heap ← heap.update w.view fun i _ => pure xs[i - w.view.first]!
      heap := {heap with arguments := heap.arguments.eraseP (·.1 == id)}
    return (heap, env)
  | .shardSum v dest =>
    let m := p.layout.size n
    let xs ← h.region v.region
    let mut values := #[]
    for pid in [:m] do
      let (first, stop) := shardBounds v m pid
      let mut total := 0
      for j in [first:stop] do total := total + xs[j]!
      values := values.push total
    return (h, (dest, ⟨.all, values, .i64⟩) :: env)
  | .shardFill v src =>
    let m := p.layout.size n
    let f ← lookup env src
    let mut xs ← h.region v.region
    let others := h.regions.eraseP (·.1 == v.region)
    for pid in [:m] do
      let (first, stop) := shardBounds v m pid
      for j in [first:stop] do xs := xs.set! j f.values[pid]!
    return ({ h with regions := (v.region, xs) :: others }, env)
  | .sum id dest | .maximum id dest =>
    let (w, _) ← h.window id
    let xs ← h.region w.view.region
    let total := windowSum w.view xs (op matches .maximum ..)
    let .one user := w.user | throw "invalid reader"
    let values := (Array.replicate (user+1) 0).set! user total
    return (h, (dest, ⟨w.user, values, w.view.ty⟩) :: env)
  | .put id x =>
    let (w, _) ← h.window id
    return (← h.update w.view fun _ _ => pure x, env)
  | .add id contributors value =>
    let (w, delta) ← h.window id
    let m := p.layout.size n
    let mut contributions := #[]
    for pid in [:m] do
      if contributors.includes pid then
        contributions := contributions.push (← argument env n m pid rank value)
    let pending := delta.append w.view.ty contributions
    return ({ h with windows := (id, w, pending) :: h.windows.eraseP (·.1 == id) }, env)
  | .close id commit =>
    let (w, _) ← h.window id
    if !commit then return (h, env)
    let some group := w.right.group?
      | return ({ h with windows := h.windows.eraseP (·.1 == id) }, env)
    let mut heap := h
    -- Overlapping handles are committed by dynamic borrow ID, not by
    -- close order or by the order of the last contribution to each one.
    for (other, prior, pending) in h.windows.mergeSort (·.1 ≤ ·.1) do
      if prior.right.group? == some group then
        let delta := pending.delta prior.view.ty
        heap ← heap.update prior.view fun _ x =>
          pure (applyDelta prior.view.ty pending.leaves.isEmpty x delta)
        heap := { heap with windows := heap.windows.eraseP (·.1 == other) }
    return (heap, env)
  | .free id => return ({ h with regions := h.regions.eraseP (·.1 == id) }, env)

/-- Inputs for offline replay, before rank placement. Capture an immutable
    region at reads, write closes, additive commits and the end of synchronous
    shard accesses, even for unprinted results. -/
structure WindowInputs where
  snapshots : Std.HashMap (Nat × Nat) UInt64 := {}
  before : Std.HashMap Nat (Array UInt64) := {}
  kernel : Std.HashMap Nat (Window × Array UInt64) := {}

private def observe (inputs : WindowInputs) (op : MemoryOp) (i n m : Nat) (rank : Nat → Fin n)
    (env : Store) (h : Heap) : Except String WindowInputs := do
  match op with
  | .add _ users value =>
    let mut snapshots := inputs.snapshots
    for pid in [:m] do
      if users.includes pid then
        snapshots := snapshots.insert (i, pid) (← argument env n m pid rank value)
    return { inputs with snapshots }
  | .sum id _ | .maximum id _ | .close id true =>
    let (w, _) ← h.window id
    if let .close .. := op then
      if w.right == .read then return inputs
    let words ← h.region w.view.region
    return { inputs with before := inputs.before.insert i words }
  | _ => return inputs

/-- Logical values at publication, including discarded waits and unprinted
    reduction results. The sequential interpreter never sees transport rows. -/
structure ProtocolInputs where
  fields : Std.HashMap Nat (Array UInt64) := {}

def ProtocolInputs.lookup (inputs : ProtocolInputs) (site pid : Nat) : Option UInt64 := do
  (← inputs.fields[site]?)[pid]?

private inductive Capture where
  | none | window | protocol
  deriving BEq

/-- Independent row-major arithmetic. Sending north takes input from
    the south. Absent incoming neighbors yield zero at the destination. -/
private def predecessor (layout : Layout) (m pid : Nat) (dir : Direction) : Option Nat := do
  match layout with
  | .flat => none
  | .ring _ => return if dir == .next then (pid + m - 1) % m else (pid + 1) % m
  | .grid rows cols pr pc =>
    let i := pid / cols
    let j := pid % cols
    match dir with
    | .north => guard (pr || i+1 < rows); return ((i+1) % rows) * cols + j
    | .south => guard (pr || i > 0); return ((i+rows-1) % rows) * cols + j
    | .west => guard (pc || j+1 < cols); return i * cols + (j+1) % cols
    | .east => guard (pc || j > 0); return i * cols + (j+cols-1) % cols
    | _ => none

/-- One execution state for the linear interpreter and the dynamic
    orchestration interpreter. Partial heaps stay encapsulated here. -/
structure Machine where
  private env : Store := []
  private heap : Heap := {}
  out : Array Output := #[]
  private inputs : WindowInputs := {}
  private fields : Std.HashMap Nat (Array UInt64) := {}

def Machine.initial : Machine := {}

private def compute (p : Program) {n : Nat} (rank : Nat → Fin n) (capture : Capture)
    (state : Machine) (i : Nat) (op : Op) : Except String Machine := do
  let m := p.layout.size n
  let mut env := state.env
  let mut heap := state.heap
  let mut out := state.out
  let mut inputs := state.inputs
  let mut fields := state.fields
  match op with
  | .spawn site k a t =>
    let some w := p.workers[k]? | throw s!"unknown worker {k}"
    let w := w.prepared
    let mut values := #[]
    for pid in [:m] do
      if t.includes pid then
        values := values.push (← w.eval (← argument env n m pid rank a))
      else values := values.push 0
    env := (site, ⟨t, values, w.output⟩) :: env
  | .exchange site src dir =>
    let f ← lookup env src
    let mut values := #[]
    for pid in [:m] do
      let value := (predecessor p.layout m pid dir).elim 0 (fun j => f.values[j]!)
      values := values.push value
    env := (site, ⟨.all, values, f.ty⟩) :: env
  | .wait site _ dest =>
    let f ← lookup env site
    if capture == .protocol then fields := fields.insert site f.values
    env := env.eraseP (·.1 == site)
    if let some id := dest then env := (id, f) :: env
    else out := out ++ outputs n site rank f
  | .fieldAdd site a b =>
    let left ← lookup env a
    let right ← lookup env b
    let values := left.values.zipWith (· + ·) right.values
    if capture == .protocol then fields := fields.insert site values
    env := (site, ⟨.all, values, .i64⟩) :: env
  | .fpField site a b ty op =>
    let left ← lookup env a
    let right ← lookup env b
    let values := left.values.zipWith (op.eval ty) right.values
    if capture == .protocol then fields := fields.insert site values
    env := (site, ⟨.all, values, ty⟩) :: env
  | .broadcast site src =>
    let f ← lookup env src
    let .one user := f.target | throw "broadcast needs one source"
    let values := Array.replicate m f.values[user]!
    if capture == .protocol then fields := fields.insert site values
    env := (site, ⟨.all, values, f.ty⟩) :: env
  | .fpReduce site src ty | .reduceMax site src ty =>
    let f ← lookup env src
    let combine := if op matches .reduceMax .. then maxWord ty else FieldOp.add.eval ty
    let some sum := Butterfly.reduce combine f.values
      | throw "empty floating-point reduction"
    let values := #[sum]
    if capture == .protocol then fields := fields.insert site values
    env := (site, ⟨.one 0, values, ty⟩) :: env
  | .reduce site src =>
    let f ← lookup env src
    let value := #[f.values.foldl (· + ·) 0]
    if capture == .protocol then fields := fields.insert site value
    env := (site, ⟨.one 0, value, .i64⟩) :: env
  | .print site => out := out ++ outputs n site rank (← lookup env site)
  | .release site => env := env.eraseP (·.1 == site)
  | .memory action =>
    if capture == .window then inputs ← observe inputs action i n m rank env heap
    let (h, e) ← heap.execute p n rank env action
    heap := h
    env := e
    if capture == .protocol then
      match action with
      | .shardSum _ dest | .sum _ dest | .maximum _ dest => fields := fields.insert dest (← lookup env dest).values
      | _ => pure ()
    if capture == .window then
      match action with
      | .dispatch first k _ =>
        for j in [:k.params.size] do
          let arg ← expect (h.arguments.lookup (first+j)) "missing kernel data"
          inputs := { inputs with kernel := inputs.kernel.insert (first+j) arg }
      | .reclaim id true =>
        -- Check the final words even if no read follows the wait.
        let some (w, _) := inputs.kernel[id]? | throw "missing kernel loan"
        if w.right != .read then
          inputs := { inputs with before := inputs.before.insert i (← h.region w.view.region) }
      | .shardFill v _ | .shardSum v _ =>
        inputs := { inputs with before := inputs.before.insert i (← h.region v.region) }
      | _ => pure ()
  return ⟨env, heap, out, inputs, fields⟩

def Machine.step (state : Machine) (p : Program) {n : Nat} (rank : Nat → Fin n)
    (i : Nat) (op : Op) : Except String Machine :=
  compute p rank .none state i op

def Machine.read (state : Machine) (site pid : Nat) : Except String UInt64 := do
  let f ← lookup state.env site
  unless f.target.includes pid do throw "PID outside field"
  expect f.values[pid]? "missing control operand"

def Machine.display (state : Machine) {n : Nat} (rank : Nat → Fin n)
    (here site : Nat) : Except String Machine := do
  let f ← lookup state.env site
  let rows := (outputs n site rank f).filter (·.rank == here)
  return { state with out := state.out ++ rows }

private def interpret (checked : CheckedProgram) (n : Nat) (capture : Capture) :
    Except String (Array Output × WindowInputs × ProtocolInputs) := do
  let p := checked.program
  let rank ← p.checkLaunch n
  let mut state : Machine := {}
  for op in p.ops, i in [:p.ops.size] do
    state ← compute p rank capture state i op
  return (state.out, state.inputs, ⟨state.fields⟩)

/-- Eager evaluation is observable only at wait. Source data is immutable
    and the verifier enforces completion before each use of a result. -/
def run (checked : CheckedProgram) (n : Nat) : Except String (Array Output) := do
  return (← interpret checked n .none).1

def windowInputs (checked : CheckedProgram) (n : Nat) : Except String WindowInputs := do
  return (← interpret checked n .window).2.1

def protocolInputs (checked : CheckedProgram) (n : Nat) : Except String ProtocolInputs := do
  return (← interpret checked n .protocol).2.2

end Reference
end LLVOS
