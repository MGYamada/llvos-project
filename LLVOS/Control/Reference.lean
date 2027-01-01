module

public import LLVOS.Control.Protocol
public import LLVOS.Control.Rights
public import LLVOS.Reference
public import LLVOS.Trace
public import LLVOS.Verify

public section

/-! The reference scheduler consumes a finite prefix of each local CFG.
    It evaluates all branch decisions from logical values, never from a
    native trace. The chosen global path is checked again as a linear
    program with fresh dynamic site numbers for independent replay. -/

namespace LLVOS.Control.Reference
open LLVOS.Reference (Machine)

inductive Stop where
  | running
  | data (op : Op)
  | edge (e : Edge)
  | choice (id : Nat) (value : Option UInt64) (dst : Nat)
  | done
  deriving Inhabited, DecidableEq

structure Cursor where
  pc : Nat := 0
  pred : Nat := 0
  offset : Nat := 0
  position : Nat := 0
  regs : Array UInt64
  nextLocal : Nat := 0
  visits : Std.HashMap Nat Nat := {}
  buffers : Std.HashMap Nat (Nat × Std.HashMap Nat UInt64) := {}
  trace : Array RankTrace.Event := #[]
  status : Stop := .running
  deriving Inhabited

def Cursor.record (s : Cursor) (kind : String) (step handle : Nat) (args : Array Nat := #[]) : Cursor :=
  { s with trace := s.trace.push ⟨kind, step, handle, args⟩ }

private def Cursor.scratch (s : Cursor) (op : Local.Op) (step : Nat) (b : SSA.Block) :
    Except String Cursor := do
  if let .alloc id words := op then
    let s := s.record "flow-local" step s.nextLocal #[ABI.control.alloc, id, 0, words]
    return {s with nextLocal := s.nextLocal + 1, buffers := s.buffers.insert id (s.nextLocal, {})}
  let some (gen, buffer) := s.buffers[op.slot]? | throw "missing rank-private allocation"
  match op with
  | .alloc .. => unreachable!
  | .store id offset value =>
    let x := value.read s.regs
    let s := s.record "flow-local" step gen #[ABI.control.store, id, offset, x.toNat]
    return {s with buffers := s.buffers.insert id (gen, buffer.insert offset x)}
  | .load id offset =>
    let x := buffer[offset]?.getD 0
    let (dst, _) := b.body[s.position]!
    let s := s.record "flow-local" step gen #[ABI.control.load, id, offset, x.toNat]
    return {s with regs := s.regs.set! dst x, position := s.position+1}
  | .free id =>
    let s := s.record "flow-local" step gen #[ABI.control.free, id, 0, 0]
    return {s with buffers := s.buffers.erase id}

private def advance (c : Code) (s : Cursor) (step : Nat) (sites : Array Nat)
    (machine : Machine) {n : Nat} (owner : Nat → Fin n) (rank fuel : Nat) :
    Except String (Cursor × Machine × Nat) := do
  let mut s := s
  let mut machine := machine
  let mut left := fuel
  while s.status == .running do
    if left == 0 then throw "control reference execution exhausted its instruction limit"
    left := left - 1
    let b := c.blocks[s.pc]!
    let scalar := c.scalar[s.pc]!
    if s.offset == 0 then
      s := s.record "flow-block" step s.pc
      s := { s with regs := ← SSA.enter scalar.phis s.pred s.regs }
    let some action := b.actions[s.offset]? | do
      let some target := scalar.exit.next s.regs | do
        s := { (s.record "flow-ret" step s.pc) with status := .done }
        break
      let some e := b.edges.find? (·.dest == target) | throw "unbound control edge"
      s := s.record "flow-edge" step s.pc #[target]
      let next := if e.drops.isEmpty && e.moves.isEmpty then Stop.running else .edge e
      s := { s with pc := target, pred := s.pc, offset := 0, position := 0, status := next }
      continue
    s := { s with offset := s.offset + 1 }
    if let .scratch op := action then
      s ← s.scratch op step scalar
      continue
    if let .resource op := action then
      s := { s with status := .data op }
      break
    if let .readRange id w arg count line := action then
      let offset := (arg.read s.regs).toNat
      let visit := s.visits[id]?.getD 0 + 1
      let some view := Verify.subrange? w.view offset count |
        throw s!"line {line}: read window iteration {visit}, offset {offset} count {count} outside slice of length {w.view.count}"
      let op := Op.memory (.borrow id { w with view := view.val })
      let s' := s.record "flow-window" step id #[visit, offset, view.val.first, count]
      s := { s' with visits := s.visits.insert id visit, status := .data op }
      break
    if let .invoke id kernel args := action then
      let values := args.map (·.read s.regs)
      for x in values do s := s.record "flow-argument" step id #[x.toNat]
      s := { s with status := .data (.memory (.dispatch id kernel values)) }
      break
    if let .apply op arg := action then
      let x := arg.read s.regs
      let some site := argumentSite? op | throw "missing dynamic argument site"
      let some resolved := setArgument op x | throw "invalid dynamic argument"
      s := { (s.record "flow-argument" step site #[x.toNat]) with status := .data resolved }
      break
    if let .observe id := action then
      machine ← machine.display owner rank sites[id]!
      s := s.record "flow-print" step sites[id]!
      continue
    let (dst, expr) := scalar.body[s.position]!
    s := { s with position := s.position + 1 }
    match action with
    | .calc => s := { s with regs := s.regs.set! dst (expr.eval s.regs) }
    | .read id pid =>
      let site := sites[id]!
      let x ← machine.read site (pid.getD 0)
      s := s.record "flow-read" step site #[pid.getD (2^64-1), x.toNat]
      s := { s with regs := s.regs.set! dst x }
    | .decide id x => s := { s with status := .choice id (some (x.read s.regs)) dst }
    | .receive id => s := { s with status := .choice id none dst }
    | _ => throw "invalid scalar step"
  return (s, machine, left)

/-- The owner must have a decision and all receivers a matching receipt
    at the head of their projected procedures. Other ranks do not join. -/
private def synchronize (c : Code) (cursors : Array Cursor) (step : Nat)
    (rounds : Array Nat) (reverseDelivery : Bool) : Except String (Array Cursor × Array Nat) := do
  for d in c.choices, id in [:c.choices.size] do
    let .choice key (some x) _ := cursors[d.owner]!.status | continue
    if id != key then continue
    let targets := d.targets cursors.size
    unless targets.all (fun r => match cursors[r]!.status with
        | .choice k none _ => k == id
        | _ => false) do continue
    let gen := rounds[id]!
    let token : Rights.Notice := ⟨id, gen, d.owner, x⟩
    let mut receipts := #[]
    let (owner, rest) := cursors.swapAt! d.owner default
    let mut cs := rest
    let mut leader := owner.record "flow-decide" step id #[gen, x.toNat]
    for r in (if reverseDelivery then targets.reverse else targets) do
      let (s, rest) := cs.swapAt! r default
      let .choice key none _ := s.status | throw "missing receive right"
      receipts := receipts.push (Rights.Receipt.mk { token with choice := key } r)
      cs := rest.set! r (s.record "flow-receive" step id #[gen, d.owner, x.toNat])
    let some (next, value) := Rights.resume token targets.toList receipts.toList |
      throw s!"choice {id}, generation {gen}: unmatched receive rights"
    -- MPI confirmations are consumed in the declaration order. Local
    -- observations of delivery have no cross-rank timestamp.
    for r in targets do
      leader := leader.record "flow-confirm" step id #[gen, r]
    cs := cs.set! d.owner leader
    for r in d.members cs.size do
      let (cursor, rest) := cs.swapAt! r default
      let s := cursor.record "flow-sync" step id #[gen, value.toNat]
      let .choice _ _ reg := s.status | throw "missing continuation"
      cs := rest.set! r { s with status := .running, regs := s.regs.set! reg value }
    return (cs, rounds.set! id next)
  throw "no enabled decision: inconsistent rank procedures"

structure Run where
  path : CheckedProgram
  out : Array Output
  events : Array (Array RankTrace.Event)

def run (p : Checked) (n : Nat) (fuel := 10000000) (reverseDelivery := false) : Except String Run := do
  discard <| Protocol.bind p n
  let base := p.program
  let owner ← base.checkLaunch n
  let c := p.code
  let nodes := c.layout.size n
  let mut cursors : Array Cursor := (Array.range n).map fun r =>
    { regs := #[r.toUInt64, n.toUInt64, nodes.toUInt64] ++ Array.replicate (SSA.registers c.scalar 0) 0 }
  let mut rounds := Array.replicate c.choices.size 0
  let mut state := Machine.initial
  let mut sites := Array.replicate p.analysis.types.size 0
  let mut ops := #[]
  let mut next := 0
  let mut remaining := fuel
  for _ in [:fuel+1] do
    for r in [:n] do
      -- Give advance sole ownership of the growing trace until it stops.
      let (cursor, rest) := cursors.swapAt! r default
      let (s, m, left) ← advance c cursor ops.size sites state owner r remaining
      remaining := left
      state := m
      cursors := rest.set! r s
    if cursors.any (fun s => s.status matches .choice ..) then
      let (cs, rs) ← synchronize c cursors ops.size rounds reverseDelivery
      cursors := cs
      rounds := rs
      continue
    let stop := cursors[0]!.status
    unless cursors.all (·.status == stop) do throw "inconsistent rank projection"
    match stop with
    | .data op =>
      if let some site := fresh op then
        sites := sites.set! site next
        next := next + 1
      let numeric := rename (fun i => sites[i]!) op
      state ← state.step base owner ops.size numeric
      ops := ops.push numeric
    | .edge e =>
      for site in e.drops do
        let op := Op.release sites[site]!
        state ← state.step base owner ops.size op
        ops := ops.push op
      let old := sites
      for (src, dst) in e.moves do sites := sites.set! dst old[src]!
    | .done =>
      let policy := if c.usesShared then some { base.policy with discover? := some true } else base.launch?
      let path ← ({base with ops, launch? := policy} : Program).check
      return ⟨path, state.out, cursors.map (·.trace)⟩
    | _ => throw "unexpected control state"
    cursors := cursors.map fun s => { s with status := .running }
  throw "control reference execution exhausted its instruction limit"

end LLVOS.Control.Reference
