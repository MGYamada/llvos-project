module

public import LLVOS.LLO1.Check
public import LLVOS.LLO1.Numeric
public import LLVOS.LLO1.IntrinsicEval

@[expose] public section

namespace LLVOS.LLO1
open ABI (Fault Access)

structure Outcome where
  results : Words
  arrays : Array Words
  error : Option String := none
  deriving Inhabited

namespace Ref

/-- Slices retain the identity of the root buffer even after moves. -/
structure View where
  root : Nat := 0
  start : Nat := 0
  length : Nat := 0
  deriving Inhabited, DecidableEq

def View.read (v : View) (mem : Array Words) (i : UInt64) : Except Fault UInt64 := do
  if i.toNat >= v.length then throw .bounds
  return mem[v.root]![v.start + i.toNat]!

def View.split (v : View) (k : Nat) : View × View :=
  ({v with length := k}, {v with start := v.start + k, length := v.length - k})

def View.snapshot (v : View) (mem : Array Words) : Words :=
  mem[v.root]!.extract v.start (v.start + v.length)

def View.write (v : View) (mem : Array Words) (values : Words) : Array Words :=
  mem.modify v.root fun xs => Id.run do
    if v.start == 0 && v.length == xs.size then return values
    let mut result := xs
    for w in values, i in [:values.size] do result := result.set! (v.start + i) w
    return result

/-- Count only entrances to original blocks. A call shares the remaining
    budget of the current output position, including on a loop backedge. -/
def calculate (f : Function) (args : Words) (views : Array View) (mem : Array Words)
    (budget : Nat) (call : Call) : Except Fault (Words × Nat) := do
  if budget == 0 then throw .limit
  let mut regs := args ++ Array.replicate (f.slots - args.size) 0
  let mut pc := 0
  let mut pred := 0
  let mut left := budget
  for _ in [:budget] do
    if left == 0 then throw .limit
    left := left - 1
    let b := f.blocks[pc]!
    regs ← (SSA.enter b.phis pred regs).mapError fun _ => Fault.bounds
    for a in b.body do
      match a with
      | .intrinsic dst fn => regs ← fn.run dst regs
      | .calc dst e =>
        let (v, remaining) ← e.eval regs left call
        regs := regs.set! dst v
        left := remaining
      | .load dst _ x i =>
        regs := regs.set! dst (← views[x]!.read mem (i.read regs))
      | _ => throw .bounds
    let some next := b.exit.next regs |
      return (b.returns.map (fun (_, v) => v.read regs), left)
    pred := pc
    pc := next
  throw .limit

def caller (fs : Array Function) : Nat → Call
  | 0 => fun _ _ _ => .error .limit
  | d+1 => fun j args fuel => calculate fs[j]! args #[] #[] fuel (caller fs d)

structure Ticket where
  targets : Array View := #[]
  error : Option String := none
  deriving Inhabited

structure Group where
  values : Words
  pending : Nat
  deriving Inhabited

structure State where
  regs : Words
  mem : Array Words
  views : Array View
  tickets : Array Ticket
  groups : List (View × Group) := []
  deriving Inhabited

def State.enter (s : State) (b : Block) (pred : Nat) : Except String State := do
  let regs ← SSA.enter b.phis pred s.regs
  let mut views := s.views
  let mut tickets := s.tickets
  for m in b.moves do
    let some src := m.inputs.lookup pred | throw "missing linear phi input"
    if m.ticket then tickets := tickets.set! m.dst s.tickets[src]!
    else views := views.set! m.dst s.views[src]!
  return {s with regs, views, tickets}

/-- Fold contributions on launch into private storage in launch and formal
    order. Count outstanding occurrences separately. Publication of this
    slice happens at its last wait, irrespective of the order of waits. -/
def State.stage (s : State) (view : View) (ty : SSA.Ty) (access : Access) (values : Words) : State :=
  let g := match s.groups.lookup view with
    | some g => g
    | none => Group.mk (view.snapshot s.mem) 0
  let next := if values.isEmpty then g.values
    else if access == .mut then values
    else g.values.zipWith (combine access ty) values
  {s with groups := (view, ⟨next, g.pending + 1⟩) :: s.groups.filter (·.1 != view)}

def State.launch (s : State) (p : Program) (dst k : Nat) (args : Array Argument)
    (budget : Nat) : Except String State := do
  let f := p.kernels[k]!
  let mut inputs := #[]
  let mut views := #[]
  let mut out := #[]
  for arg in args do
    match arg with
    | .scalar _ v =>
      inputs := inputs.push (v.read s.regs)
      views := views.push ({} : View)
    | .slice id ty access =>
      let view := s.views[id]!
      inputs := inputs.push view.length.toUInt64
      views := views.push view
      if access.output then out := out.push (view, ty, access)
  let n := out[0]!.1.length
  unless out.all (·.1.length == n) do throw "launch output length mismatch"
  let mut results := Array.replicate out.size (#[] : Words)
  let mut error := none
  let call := caller p.functions p.functions.size
  for i in [:n] do
    match calculate f (inputs.push i.toUInt64) views s.mem budget call with
    | .error fault =>
      let detail := if fault == .limit then
          s!" in {f.name} (basic block entries per output index limited to {budget}, set --kernel-limit=N)"
        else ""
      error := some s!"kernel failed at wait: output index {i}: {fault.message}{detail}"
      break
    | .ok (row, _) =>
      for j in [:out.size] do results := results.modify j (·.push row[j]!)
  let mut next := s
  for (view, ty, access) in out, xs in results do
    next := next.stage view ty access (if error.isSome then #[] else xs)
  return {next with tickets := s.tickets.set! dst ⟨out.map Prod.fst, error⟩}

/-- Retire one output occurrence. Multiple formals of the same launch can
    contribute to a single slice. Its final occurrence publishes the group. -/
def State.retire (s : State) (view : View) : Except String State := do
  let some g := s.groups.lookup view | throw "missing staged output"
  let others := s.groups.filter (·.1 != view)
  if g.pending == 1 then
    return {s with groups := others, mem := view.write s.mem g.values}
  return {s with groups := (view, {g with pending := g.pending - 1}) :: others}

def State.wait (s : State) (id : Nat) : Except String State := do
  let ticket := s.tickets[id]!
  if let some msg := ticket.error then throw msg
  let mut next := s
  for view in ticket.targets do next ← next.retire view
  return {next with tickets := s.tickets.set! id {}}

def State.step (s : State) (p : Program) (limit : Nat) (a : Action) : Except String State := do
  match a with
  | .intrinsic dst fn =>
    let regs ← (fn.run dst s.regs).mapError fun fault => s!"entry {fault.message}"
    return {s with regs}
  | .calc dst e =>
    let (w, _) ← (e.eval s.regs (2^64-1) (caller p.functions p.functions.size)).mapError
      fun fault => s!"entry {fault.message}"
    return {s with regs := s.regs.set! dst w}
  | .load dst _ id x =>
    let v ← (s.views[id]!.read s.mem (x.read s.regs)).mapError fun fault => s!"entry {fault.message}"
    return {s with regs := s.regs.set! dst v}
  | .alloc dst ty n init =>
    let length := (n.read s.regs).toNat
    unless 0 < length && length < 2^63 / (bitsFor ty / 8) do throw "invalid allocation length"
    return {s with
      mem := s.mem.set! dst (Array.replicate length (init.read s.regs))
      views := s.views.set! dst ⟨dst, 0, length⟩}
  | .split l r src cut =>
    let v := s.views[src]!
    let k := (cut.read s.regs).toNat
    unless 0 < k && k < v.length do
      throw s!"split must be strictly inside the slice (offset {k}, length {v.length})"
    let (left, right) := v.split k
    return {s with views := (s.views.set! l left).set! r right}
  | .merge dst l r =>
    let v := s.views[l]!
    return {s with views := s.views.set! dst {v with length := v.length + s.views[r]!.length}}
  | .launch dst k args => s.launch p dst k args limit
  | .wait t => s.wait t
  | .release x => return {s with mem := s.mem.set! s.views[x]!.root #[]}

def run (p : Program) (inputs : Inputs) (limit : Nat) (entryFuel := 2^64-1) : Except String Outcome := do
  unless 0 < limit && limit < 2^63 do throw "invalid kernel execution limit"
  let f := p.entry
  let mut mem := Array.replicate f.slots (#[] : Words)
  let mut views := Array.replicate f.slots ({} : View)
  for param in f.params, i in [:f.params.size] do
    if param.access != .scalar then
      let xs := inputs.arrays[i]!.getD #[]
      if xs.size != inputs.values[i]!.toNat then throw s!"missing external array {param.name}"
      mem := mem.set! i xs
      views := views.set! i ⟨i, 0, xs.size⟩
  let regs := inputs.values ++ Array.replicate (f.slots - inputs.values.size) 0
  let mut s : State := {regs, mem, views, tickets := Array.replicate f.slots {}}
  let mut pc := 0
  let mut pred := 0
  for _ in [:entryFuel] do
    let b := f.blocks[pc]!
    s ← s.enter b pred
    for a in b.body, i in [:b.body.size] do
      match s.step p limit a with
      | .ok next => s := next
      | .error msg =>
        let line := b.lines[i]?.getD 0
        let msg := if line != 0 && (a matches .split ..) then s!"{msg} at line {line}" else msg
        return ⟨#[], s.mem.extract 0 f.params.size, some msg⟩
    let some next := b.exit.next s.regs |
      return ⟨b.returns.map (fun (_, v) => v.read s.regs), s.mem.extract 0 f.params.size, none⟩
    pred := pc
    pc := next
  throw s!"reference entry {f.name} exhausted its limit of {entryFuel} basic block entries (reference only)"

end Ref

def runReference (p : Program) (size : Nat) (args : List String)
    (limit := ABI.defaultLimit) : Except String Outcome := do
  Ref.run p (← p.inputs size args) limit

end LLVOS.LLO1
