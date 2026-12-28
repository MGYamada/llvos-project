module

public import LLVOS.Control.IR

@[expose] public section

/-! Revalidate numeric boot graphs at admission. A block is checked once
    against its incoming obligations. Each successor (including an already
    visited loop header) must reproduce its canonical entry exactly. -/

namespace LLVOS.Control

deriving instance DecidableEq for Check.Slot

abbrev Live := List (Nat × Check.Slot)

structure Entry where
  slots : Live := []
  world : World := .active 0
  privateBuffers : Local.Owners := []
  deriving Inhabited, DecidableEq

def live (env : Check.Env) : Live :=
  env.slots.toList.zipIdx.filterMap fun (s, i) => match s with
    | .consumed | .field _ .released => none
    | _ => some (i, s)

def restore (state : Entry) (next : Nat) : Except String Check.Env := do
  let mut env : Check.Env := {}
  for _ in [:next] do env := env.push .consumed
  for (k, slot) in state.slots do
    unless k < next do throw "resource does not dominate block"
    env := env.set! k slot
  return env

def movable : Check.Slot → Bool
  | .region .. | .returned .. | .consumed => false
  | _ => true

def Edge.lookup (e : Edge) (id : Nat) : Nat :=
  (e.moves.toList.lookup id).getD id

def Edge.rekey (e : Edge) (item : Nat × Check.Slot) : Nat × Check.Slot :=
  let slot := match item.2 with
    | .exchange x => Check.Slot.exchange (e.lookup x)
    | s => s
  (e.lookup item.1, slot)

def Edge.used (e : Edge) := e.drops.toList ++ e.moves.toList.map Prod.fst

def Edge.discarded (e : Edge) (slots : Live) : Live :=
  slots.filter (fun p => e.drops.contains p.1)

def Edge.moved (e : Edge) (slots : Live) : Live :=
  (slots.filter (fun p => !e.drops.contains p.1)).map e.rekey

def ownedField (s : Check.Slot) : Bool := s matches .field _ .owned

def Edge.validate (e : Edge) (types : Array ScalarType) (entry : Entry) : Except String Unit := do
  unless (e.discarded entry.slots).length == e.drops.size do
    throw "missing field at end of scope"
  for (src, dst) in e.moves do
    let some s := entry.slots.lookup src | throw "missing linear phi input"
    if s matches .region .. then
      -- Region moves are a permutation of existing, equally shaped
      -- allocations. Destination uniqueness is checked by transfer.
      unless entry.slots.lookup dst == some s do throw "region phi changes extent or storage kind"
      if entry.slots.any (fun p => p.2.loan.any (·.view.region == src)) then
        throw "region phi moves a borrowed allocation"
    else unless movable s do throw "invalid linear phi transfer"
    unless src < types.size && types[src]? == types[dst]? do
      throw "invalid linear phi transfer or element type"
  for (id, s) in entry.slots do
    if s matches .inputRead .. then
      unless (entry.slots.lookup (id+1) matches some (.task ..) | some (.inputRead ..)) &&
          e.lookup (id+1) == e.lookup id + 1 do
        throw "stencil ticket separated from its input read"
    if let some group := s.loan.bind (·.right.group?) then
      unless e.lookup group == group do throw "accumulation epoch identity changed"

def Edge.transfer (e : Edge) (types : Array ScalarType) (entry : Entry) :
    Except String Entry := do
  unless e.used.Nodup do throw "a linear input was consumed twice on the same edge"
  unless (e.discarded entry.slots).all (fun p => ownedField p.2) do
    throw "only owned fields may leave scope"
  e.validate types entry
  let moved := e.moved entry.slots
  unless (moved.map Prod.fst).Nodup do throw "linear phi overwrites a live resource"
  return { entry with slots := moved.mergeSort (·.1 ≤ ·.1) }

def checkScalar (c : Code) (idx : SSA.Index) (defs : SSA.Defs) (types : Array ScalarType)
    (i k : Nat) (env : Check.Env) (last : Option Op) (a : Action) : Except String Unit := do
  let some (_, expr) := c.scalar[i]!.body[k]? | throw "extra scalar action"
  match a, expr with
  | .resource .., _ | .observe .., _ | .apply .., _ | .readRange .., _ => throw "expected a scalar action"
  | .calc, .external .. => throw "missing external effect"
  | .calc, _ => pure ()
  | .scratch (.load ..), .external 64 => pure ()
  | .read site pid, .external 64 =>
    let (members, _) ← Check.field env site
    unless types[site]? == some .i64 do throw "control requires an integer field"
    if let some user := pid then
      unless members.includes user do throw "control read outside field membership"
    else
      let some (.broadcast dst _) := last | throw "expected a broadcast before replicated read"
      unless site == dst do throw "wrong replicated control value"
  | .decide id x, .external 1 =>
    unless id < c.choices.size do throw "unknown decision"
    SSA.use defs idx i (k+1) (.int 1) x
  | .receive id, .external 1 =>
    unless id < c.choices.size do throw "unknown receive right"
  | _, _ => throw "control effect type mismatch"

def checkBlock (c : Code) (p : Program) (idx : SSA.Index) (defs : SSA.Defs)
    (types : Array ScalarType) (i next : Nat) (entry : Entry) : Except String (Entry × Nat) := do
  let b := c.blocks[i]!
  let scalar := c.scalar[i]!
  let mut env ← restore entry next
  let mut world := entry.world
  let mut buffers := entry.privateBuffers
  let mut last := none
  let mut k := 0
  Check.checkSequence { p with ops := b.actions.filterMap Action.op? }
  for a in b.actions do
    if let .scratch op := a then
      buffers ← Local.check buffers op
      if let .store _ _ value := op then SSA.use defs idx i (k+1) (.int 64) value
      last := none
      if !a.scalar then continue
    if let .observe site := a then
      discard <| Check.field env site
      last := none
      continue
    if let some op := a.op? then
      if let .readRange _ w offset count line := a then
        unless w.right == .read && 0 < count && count ≤ w.view.count && 0 < line && line < 2^64 do
          throw "invalid dynamic read window"
        unless offset matches .reg .. do throw "expected an offset register"
        (SSA.use defs idx i (k+1) (.int 64) offset).mapError fun why => s!"line {line}: window offset requires a dominating i64 register ({why})"
      if let .apply _ arg := a then
        SSA.use defs idx i (k+1) (.int 64) arg
        let some _ := setArgument op 0 | throw "invalid dynamic argument template"
        let worker := match op with
          | .spawn _ w .. | .memory (.launch _ _ w _) => some w
          | _ => none
        -- Stencil parameter types are checked individually by siteTypes.
        unless (op matches .memory (.stencil ..)) ||
            worker.bind (fun w => p.workers[w]?.map (·.input)) == some .i64 do
          throw "dynamic argument requires an i64 worker"
      if op matches .print .. then throw "a print must be a rank-local observation"
      env ← Check.step p env op
      if let some ev := op.event? then
        let some w := world.step ev | throw "invalid task lifecycle"
        world := w
      last := some op
    else
      checkScalar c idx defs types i k env last a
      last := none
      k := k + 1
  unless k == scalar.body.size do throw "missing scalar actions"
  let targets := scalar.exit.targets.eraseDups
  unless b.edges.toList.map Edge.dest == targets do throw "inconsistent control edges"
  if targets.isEmpty then
    unless buffers.isEmpty do throw "unreleased rank-private allocation at exit"
    unless (World.trace world [.drain, .finalize, .close]) == some .closed &&
        !env.slots.any Check.Slot.outstanding do throw "unreturned resource at exit"
  return (⟨live env, world, buffers⟩, env.slots.size)

def Entry.closed (s : Entry) : Bool :=
  s.privateBuffers.isEmpty && s.slots.all (fun v => !v.2.outstanding) &&
    World.trace s.world [.drain, .finalize, .close] == some .closed

def follows (states : Array Entry) (types : Array ScalarType) (s : Entry) (e : Edge) : Bool :=
  match e.transfer types s with
  | .ok t => decide (states[e.dest]? = some t)
  | .error _ => false

/-- A derivation of a block, before assigning successor entries. This is
    temporary evidence for admission and is never serialized. -/
structure Record (c : Code) (idx : SSA.Index) (defs : SSA.Defs) (types : Array ScalarType) where
  pc : Nat
  start : Entry
  next : Nat
  finish : Entry
  count : Nat
  checked : checkBlock c (c.static idx) idx defs types pc next start = .ok (finish, count)

def attested {α : Type} (result : Except String α) :
    Except String {value // result = .ok value} :=
  match result with
  | .ok v => .ok ⟨v, rfl⟩
  | .error e => .error e

variable {c : Code} {idx : SSA.Index} {defs : SSA.Defs} {types : Array ScalarType}

def recorded (entries : Array Entry) (rows : Array (Option (Record c idx defs types)))
    (i : Nat) : Bool :=
  match rows[i]?.join, c.blocks[i]? with
  | some row, some b =>
    decide (row.pc = i ∧ entries[i]? = some row.start) &&
    (!b.edges.isEmpty || row.finish.closed) &&
    b.edges.toList.all (follows entries types row.finish)
  | _, _ => false

/-- Every outgoing edge returns precisely the resources expected at its
    destination. This includes back edges and edges skipped by a run. -/
def Admitted (c : Code) (idx : SSA.Index) (defs : SSA.Defs) (types : Array ScalarType)
    (entries : Array Entry) : Prop :=
  ∀ i b, c.blocks[i]? = some b →
    ∃ start next finish count, entries[i]? = some start ∧
      checkBlock c (c.static idx) idx defs types i next start = .ok (finish, count) ∧
      (b.edges.isEmpty → finish.closed) ∧
      ∀ e ∈ b.edges, ∃ dest, entries[e.dest]? = some dest ∧ e.transfer types finish = .ok dest

theorem coverage {entries : Array Entry} {rows : Array (Option (Record c idx defs types))}
    (ok : (List.range c.blocks.size).all (recorded entries rows)) :
    Admitted c idx defs types entries := by
  intro i b atPC
  have valid := List.all_eq_true.mp ok i (List.mem_range.mpr
    (Array.getElem?_eq_some_iff.mp atPC).choose)
  simp only [recorded, atPC] at valid
  cases hit : rows[i]?.join with
  | none => simp [hit] at valid
  | some row =>
    simp only [hit, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨⟨pc, start⟩, exit⟩, edges⟩ := valid
    refine ⟨row.start, row.next, row.finish, row.count, start, pc ▸ row.checked, ?_, ?_⟩
    · intro last
      simpa [last] using exit
    · intro e he
      have step := List.all_eq_true.mp edges e (Array.mem_toList_iff.mpr he)
      unfold follows at step
      split at step <;> try contradiction
      next dest transfer => exact ⟨dest, of_decide_eq_true step, transfer⟩

structure Analysis (c : Code) where
  cfg : SSA.Index
  types : Array ScalarType
  defs : SSA.Defs
  entries : Array Entry
  validated : SSA.validate c.scalar true = .ok cfg
  initial : entries[0]? = some { slots := [] }
  covered : Admitted c cfg defs types entries

def analyze (c : Code) : Except String (Analysis c) := do
  let ⟨idx, validated⟩ ← attested (SSA.validate c.scalar true)
  unless c.blocks.size == c.scalar.size do throw "mismatched boot graph sizes"
  let buffers := c.blocks.toList.flatMap fun b => b.actions.toList.filterMap fun a => match a with
    | .scratch (.alloc id _) => some id
    | _ => none
  unless buffers.Nodup do throw "duplicate rank-private allocation site"
  for choice in c.choices do choice.check
  let defs ← SSA.infer c.scalar 3
  let p := c.static idx
  Check.header p
  let types ← p.siteTypes
  let mut states := (Array.replicate c.blocks.size (none : Option Entry)).set! 0 (some {})
  let mut rows := Array.replicate c.blocks.size (none : Option (Record c idx defs types))
  let mut next := 0
  for i in idx.order do
    let some state := states[i]! | throw "missing block entry"
    let ⟨(out, count), checked⟩ ← (attested (checkBlock c p idx defs types i next state)).mapError
      fun s => s!"block {i}: {s}"
    rows := rows.set! i (some ⟨i, state, next, out, count, checked⟩)
    next := count
    for e in c.blocks[i]!.edges do
      let t ← e.transfer types out
      if let some prev := states[e.dest]! then
        unless prev == t do throw s!"inconsistent resource invariant on edge {i} -> {e.dest}"
      else states := states.set! e.dest (some t)
  let entries : Array Entry := states.map (·.getD { slots := [] })
  if start : entries[0]? = some ({ slots := [] } : Entry) then
    if all : (List.range c.blocks.size).all (recorded entries rows) then
      return ⟨idx, types, defs, entries, validated, start, coverage all⟩
  throw "incomplete control-flow admission"

structure SourceSite where
  line : Nat
  name : String

/-- Diagnostic information for placement-dependent checks. Only Code
    goes into an executable or a trace. Decoded graphs have no source map. -/
structure SourceMap where
  file : String := ""
  choices : Array SourceSite := #[]
  blocks : Array SourceSite := #[]
  extracts : Array (Array SourceSite) := #[]

structure Checked where
  code : Code
  analysis : Analysis code
  admitted : analyze code = .ok analysis
  source : SourceMap := {}

def Code.check (c : Code) : Except String Checked :=
  match h : analyze c with
  | .ok a => .ok ⟨c, a, h, {}⟩
  | .error s => .error s

def Checked.program (p : Checked) := p.code.static p.analysis.cfg

def Checked.needsV9 (p : Checked) : Bool :=
  p.program.needsV9 || p.code.blocks.any fun b => b.actions.any (· matches .readRange ..)

def Checked.decodeGraphVersioned (s : String) : Except String (Checked × Nat) := do
  let json ← Lean.Json.parse s
  let version ← json.getObjValAs? Nat "version"
  unless version == CheckedProgram.imageVersion || version == 8 do
    throw "unsupported LLVOS control image version"
  let c ← json.getObjValAs? Code "control"
  unless c.encodeAt version == s do throw "noncanonical control image"
  let p ← c.check
  if version == 8 && p.needsV9 then throw "control program requires LLVOS image version 9"
  return (p, version)

def Checked.decodeGraph (s : String) : Except String Checked :=
  (Checked.decodeGraphVersioned s).map Prod.fst

end LLVOS.Control
