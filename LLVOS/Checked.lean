module

public import LLVOS.Borrow
public import LLVOS.Types

public section

/-! Validate the numeric IR independently of source names. A decoded image
    and a program constructed in Lean have exactly the same obligations as
    compiler output. Split and merge are erased, so a slice is checked
    against its live allocation and all outstanding range loans. -/

namespace LLVOS
namespace Check

/-- The site table seen by a prefix of the numeric checker. These entries
    are transient. The image stores the operators that reconstruct them. -/
inductive Slot where
  | field (members : Target) (access : Access)
  | group (members : Target)
  | exchange (src : Nat)
  | region (total : Nat) (shared : Bool)
  | task (view : Slice)
  | inputRead (view : Slice)
  | window (w : Window)
  | returned (w : Window)
  | consumed
  deriving Inhabited

@[expose] def Slot.loan : Slot → Option Loan
  | .task v => some ⟨v, .write⟩
  | .inputRead v => some ⟨v, .read⟩
  | .window w | .returned w => some ⟨w.view, w.right⟩
  | _ => none

/-- Site numbers never change. Only outstanding loans are visited when
    reserving a range, finding an epoch, or settling returned windows.
    Coverage prevents hidden conflicts. A site occurs at most once, so
    removing a loan can stop at its first occurrence. -/
structure Env where
  slots : Array Slot := #[]
  active : List Nat := []
  distinct : active.Nodup := by simp
  bound : ∀ i ∈ active, i < slots.size := by simp
  covers : ∀ {i s}, slots[i]? = some s → s.loan.isSome → i ∈ active := by simp

namespace Env

@[expose] def push (e : Env) (s : Slot) : Env :=
  let active := if s.loan.isSome then e.slots.size :: e.active else e.active
  { slots := e.slots.push s, active
    distinct := by
      unfold active
      split
      · exact List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (e.bound _ h), e.distinct⟩
      · exact e.distinct
    bound := by
      intro i mem
      rw [Array.size_push]
      suffices i = e.slots.size ∨ i ∈ e.active from this.elim
        (fun eq => eq.symm ▸ Nat.lt_succ_self _) (fun old => Nat.lt_succ_of_lt (e.bound i old))
      unfold active at mem
      split at mem <;> simp_all
    covers := by
      intro i b found loan
      rw [Array.getElem?_push] at found
      split at found
      next same =>
        cases found
        simp [active, loan, same]
      · have old := e.covers found loan
        unfold active
        split <;> simp [old] }

/-- A deferred contribution stays at its original active site. Its slot
    changes from open to returned without dropping and reinserting a loan. -/
@[expose] def set! (e : Env) (i : Nat) (s : Slot) : Env :=
  let active := if s.loan.isSome && i < e.slots.size then
      if (e.slots[i]?.bind Slot.loan).isSome then e.active else i :: e.active.erase i
    else e.active.erase i
  { slots := e.slots.set! i s, active
    distinct := by
      unfold active
      split
      · split
        · exact e.distinct
        · exact List.nodup_cons.mpr ⟨e.distinct.not_mem_erase, e.distinct.erase _⟩
      · exact e.distinct.erase _
    bound := by
      intro j mem
      simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      unfold active at mem
      split at mem
      next live =>
        split at mem
        · exact e.bound _ mem
        rcases List.mem_cons.mp mem with rfl | h
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at live
          exact live.2
        · exact e.bound j (List.mem_of_mem_erase h)
      · exact e.bound j (List.mem_of_mem_erase mem)
    covers := by
      intro k b found loan
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at found
      split at found
      next same =>
        subst k
        split at found
        next valid =>
          cases found
          simp only [active, loan, valid, decide_true, Bool.and_self, ite_true]
          split
          next prior =>
            obtain ⟨x, site, held⟩ := Option.bind_eq_some_iff.mp (Option.isSome_iff_exists.mp prior).choose_spec
            exact e.covers site (by simp [held])
          · exact List.mem_cons_self
        · contradiction
      next ne =>
        have old := e.covers found loan
        have mem := (List.mem_erase_of_ne (Ne.symm ne)).mpr old
        unfold active
        split
        · split
          · exact old
          · exact List.mem_cons_of_mem _ mem
        · exact mem }

@[expose] def compatible (e : Env) (l : Loan) : Bool :=
  e.active.all fun i => (e.slots[i]?.bind Slot.loan).all l.compatible

theorem compatible_iff (e : Env) (l : Loan) :
    e.compatible l = true ↔ ∀ {i : Nat} {x}, e.slots[i]?.bind Slot.loan = some x → l.compatible x = true := by
  rw [compatible, List.all_eq_true]
  constructor
  · intro all i x held
    obtain ⟨s, site, loan⟩ := Option.bind_eq_some_iff.mp held
    simpa [held] using all i (e.covers site (by simp [loan]))
  · intro safe i _
    cases h : e.slots[i]?.bind Slot.loan with
    | none => rfl
    | some x => exact safe h

/-- A commit updates only returned tickets of this group. -/
@[expose] def commit (e : Env) (g i : Nat) : Env :=
  match e.slots[i]? with
  | some (.returned w) => if w.right.group? == some g then e.set! i .consumed else e
  | _ => e

@[expose] def settle (e : Env) (g : Nat) : Env :=
  e.active.foldl (fun t i => t.commit g i) e

end Env

/-- Site numbers are fresh, consecutive and never reused, even after free.
    A wait changes the state of its own ticket in place. -/
@[expose] def fresh (env : Env) (id : Nat) (s : Slot) : Except String Env := do
  unless id == env.slots.size do throw s!"expected fresh site {env.slots.size}, got {id}"
  return env.push s

@[expose] def target (p : Program) (t : Target) : Except String Unit := do
  if let .one i := t then
    if i ≥ p.layout.size 2147483647 then throw s!"invalid logical process {i}"

@[expose] def field (env : Env) (id : Nat) : Except String (Target × Access) := do
  let some (.field t a) := env.slots[id]? | throw s!"expected live field at site {id}"
  if a == .released || a == .writer then throw s!"unavailable field at site {id}"
  return (t, a)

@[expose] def access (env : Env) (id : Nat) (step : Action) : Except String Env := do
  let (t, a) ← field env id
  let some a' := a.step step | throw s!"invalid field transition at site {id}"
  return env.set! id (.field t a')

@[expose] def argument (env : Env) (t : Target) (a : Arg) : Except String Unit := do
  if let .field id := a then
    let (domain, _) ← field env id
    unless domain == .all || domain == t do throw s!"field {id} does not cover participants"

@[expose] def reserve (env : Env) (v : Slice) (right : Right) : Except String Unit := do
  let some (.region total shared) := env.slots[v.region]? | throw s!"invalid allocation {v.region}"
  unless v.total == total && v.shared == shared && v.count > 0 && v.stop ≤ total do
    throw s!"invalid slice of allocation {v.region}"
  unless env.compatible ⟨v, right⟩ do
    throw s!"conflicting loan on allocation {v.region}"

@[expose] def window (env : Env) (id : Nat) (kernel := false) : Except String Window := do
  let some (.window w) := env.slots[id]? | throw s!"expected open window at site {id}"
  unless (w.route == .kernel) == kernel do throw "wrong kind of window or kernel loan"
  return w

@[expose] def activeEpoch (env : Env) (region : Nat) (closing : Option Nat := none)
    (kernel := false) : Option Nat :=
  -- All open additive handles on this allocation share the same epoch.
  env.active.findSome? fun (i : Nat) => match env.slots[i]? with
    | some (.window w) => if w.view.region == region && closing != some i &&
        (w.route == .kernel) == kernel then w.right.group? else none
    | _ => none

@[expose] def close (env : Env) (id : Nat) (commit : Bool) (kernel := false) : Except String Env := do
  let w ← window env id kernel
  let some group := w.right.group? | do
    unless commit do throw "ordinary window must close immediately"
    return env.set! id .consumed
  let last := (activeEpoch env w.view.region (some id) kernel).isNone
  unless commit == last do throw "incorrect accumulation commit boundary"
  if !last then return env.set! id (.returned w)
  return (env.set! id .consumed).settle group

/-- Check actual live ranges, not just the signature saved in a dispatch. -/
@[expose] def kernelReady (env : Env) (first : Nat) (k : SliceKernel) : Bool := Id.run do
  let mut length := none
  for p in k.params, i in [:k.params.size] do
    let some (.window w) := env.slots[first+i]? | return false
    if w.route != .kernel || w.param != p then return false
    if p.mode != .read then
      if let some n := length then
        if n != w.view.count then return false
      length := some w.view.count
  return length.isSome

@[expose] def memory (p : Program) (env : Env) (op : MemoryOp) : Except String Env := do
  match op with
  | .alloc v =>
    unless v.first == 0 && v.total == v.count && v.count > 0 && v.count < 2^60 do
      throw "invalid allocation extent"
    fresh env v.region (.region v.total v.shared)
  | .launch ticket v k _ =>
    unless k < p.workers.size do throw s!"unknown worker {k}"
    reserve env v .write
    fresh env ticket (.task v)
  | .startRead id v =>
    unless v.first == 0 && v.count == v.total && 0 < v.count do
      throw "neighbors requires a complete nonempty input"
    reserve env v .read
    fresh env id (.inputRead v)
  | .stencil ticket dst src k =>
    let some (.inputRead v) := env.slots[ticket-1]? | throw "missing stencil input"
    unless k.worker < p.workers.size && v.region == src && dst.first == 0 && dst.count == dst.total &&
        dst.count == v.count do throw "invalid stencil dimensions, source or worker"
    reserve env dst .write
    fresh env ticket (.task dst)
  | .finishRead id region =>
    let some (.inputRead v) := env.slots[id]? | throw "missing stencil input"
    let some .consumed := env.slots[id+1]? | throw "stencil still running"
    unless v.region == region do throw "wrong stencil input"
    return env.set! id .consumed
  | .awaitTask ticket =>
    let some (.task _) := env.slots[ticket]? | throw s!"expected pending task {ticket}"
    return env.set! ticket .consumed
  | .borrow id w =>
    target p w.user
    w.checkMode
    reserve env w.view w.right
    if let .accumulate group := w.right then
      unless group == (activeEpoch env w.view.region).getD id do
        throw "invalid accumulation group"
    fresh env id (.window w)
  | .shardSum v dest =>
    reserve env v .read
    fresh env dest (.field .all .owned)
  | .shardFill v src =>
    unless (← field env src).1 == .all do throw "shard.fill needs a full field"
    reserve env v .write
    return env
  | .sum id dest =>
    let w ← window env id
    unless w.right == .read do throw "sum requires read access"
    fresh env dest (.field w.user .owned)
  | .put id _ =>
    unless (← window env id).right == .write do throw "put requires write access"
    return env
  | .add id users value =>
    let w ← window env id
    unless w.right.group?.isSome && w.user == users do throw "incorrect accumulation participants"
    argument env users value
    return env
  | .close id commit => close env id commit
  | .lend id w =>
    unless w.route == .kernel && w.user == .all do throw "invalid kernel loan"
    reserve env w.view w.right
    if let .accumulate group := w.right then
      unless group == (activeEpoch env w.view.region none true).getD id do
        throw "invalid kernel accumulation group"
    fresh env id (.window w)
  | .dispatch first k _ =>
    unless kernelReady env first k do throw "kernel signature, loan or output length mismatch"
    return env
  | .reclaim id commit => close env id commit true
  | .free id =>
    let some (.region total shared) := env.slots[id]? | throw s!"invalid allocation {id}"
    reserve env ⟨id, total, 0, total, shared, none⟩ .write
    return env.set! id .consumed

@[expose] def step (p : Program) (env : Env) (op : Op) : Except String Env := do
  match op with
  | .spawn ticket k arg members =>
    unless k < p.workers.size do throw s!"unknown worker {k}"
    target p members
    argument env members arg
    fresh env ticket (.group members)
  | .exchange ticket src dir =>
    unless p.layout.directions.contains dir do throw "direction outside system topology"
    unless (← field env src).1 == .all do throw "exchange needs a full field"
    fresh (← access env src .borrowRead) ticket (.exchange src)
  | .wait ticket members dest =>
    let env ← match env.slots[ticket]? with
      | some (.group t) => do
        unless members == t do throw "group wait membership mismatch"
        pure env
      | some (.exchange src) => do
        unless members == .all do throw "exchange wait membership mismatch"
        access env src .endRead
      | _ => throw s!"expected pending group or exchange {ticket}"
    if let some id := dest then
      unless id == ticket do throw "wait result must use its own ticket"
      return env.set! ticket (.field members .owned)
    return env.set! ticket .consumed
  | .fieldAdd dest a b | .fpField dest a b .. =>
    let left ← field env a
    let right ← field env b
    unless left.1 == .all && right.1 == .all do
      throw (if let .fpField _ _ _ _ .mul := op then "field.mul requires two full fields"
             else "field.add requires two full fields")
    fresh env dest (.field .all .owned)
  | .broadcast dest src =>
    unless (← field env src).1 != .all do throw "broadcast requires a single-PID result"
    fresh env dest (.field .all .owned)
  | .reduce dest src | .fpReduce dest src _ =>
    unless (← field env src).1 == .all do throw "reduction needs a full field"
    fresh env dest (.field (.one 0) .owned)
  | .print id =>
    let _ ← field env id
    return env
  | .release id => access env id .release
  | .memory op => memory p env op

/-- No borrowed argument can be omitted, reused by another dispatch or
    supplied from another branch. Recheck inside each control block. -/
def kernelSequence (ops : Array Op) : Except String Unit := do
  let mut count := 0
  let mut start := 0
  for op in ops do
    match op with
    | .memory (.lend id _) =>
      if count == 0 then start := id
      unless id == start + count do throw "kernel arguments must be consecutive"
      count := count + 1
    | .memory (.dispatch first k _) =>
      unless count > 0 && first == start && count == k.params.size do throw "missing kernel arguments"
      count := 0
    | _ => unless count == 0 do throw "interrupted kernel argument list"
  unless count == 0 do throw "kernel loans without dispatch"

def checkSequence (p : Program) : Except String Unit := do
  kernelSequence p.ops
  if let .ring (.fixed m) := p.layout then
    unless m > 0 && m ≤ 2147483647 do throw "invalid ring size"
  if let .grid rows cols .. := p.layout then
    unless 0 < rows * cols && rows * cols ≤ 2147483647 do throw "invalid grid size"
  -- Read slots are issued in reverse order immediately before the write
  -- ticket and discharged in forward order immediately after its wait.
  let mut reads : Array (Nat × Slice) := #[]
  for op in p.ops, i in [:p.ops.size] do
    match op with
    | .broadcast _ src =>
      unless i > 0 && (match p.ops[i-1]? with
        | some (.reduce id _) | some (.fpReduce id ..) | some (.memory (.sum _ id)) => id == src
        | _ => false) do throw "broadcast must follow its reduction"
    | .memory (.startRead id v) =>
      unless p.ops[i+1]? matches some (.memory (.startRead ..)) | some (.memory (.stencil ..)) do
        throw "missing stencil launch"
      reads := reads.push (id, v)
    | .memory (.stencil ticket dst _ s) =>
      let some w := p.workers[s.worker]? | throw "unknown stencil worker"
      let args := s.inputs w
      let count := Stencil.readCount args
      unless count > 0 && reads.size == count && ticket ≥ count do
        if s.args.isEmpty && w.legacyPair then throw "missing stencil center input"
        throw "invalid stencil center input or read count"
      for (id, v) in reads, j in [:count] do
        unless id + count == ticket + j do throw "wrong stencil ticket"
        unless v.total == dst.total do throw "invalid stencil dimensions"
      if s.args.isEmpty && !w.legacyPair && !dst.ty.isFloat && dst.count < 2 then
        throw "neighbors requires at least two words"
      reads := #[]
    | .memory (.finishRead id _) =>
      unless i > 0 && (p.ops[i-1]? == some (.memory (.awaitTask (id+1))) ||
          (match p.ops[i-1]? with
           | some (.memory (.finishRead prev _)) => prev == id+1
           | _ => false)) do
        throw "stencil input return must follow its task wait"
    | _ => pure ()

def header (p : Program) : Except String Unit := do
  checkSequence p
  for worker in p.workers do workerTypes worker

/-- The same numeric transitions are used for validation and for reasoning
    about an arbitrary prefix of the erased program. -/
@[expose] def run (p : Program) : Env → Nat → List Op → Except String Env
  | env, _, [] => .ok env
  | env, i, op :: ops =>
    match step p env op with
    | .error e => .error s!"operation {i}: {e}"
    | .ok env' => run p env' (i+1) ops

@[expose] def Slot.outstanding : Slot → Bool
  | .field _ .owned | .field _ .released | .consumed => false
  | _ => true

private def finished (env : Env) : Except String Unit :=
  match env.slots.findIdx? Slot.outstanding with
  | none => .ok ()
  | some i => .error s!"live resource at site {i} at shutdown"

def validate (p : Program) : Except String Unit := do
  header p
  let env ← run p {} 0 p.ops.toList
  let _ ← p.siteTypes
  finished env

/-- Extract a complete replay and the final absence of pending resources. -/
theorem validate_run {p : Program} (ok : validate p = .ok ()) :
    ∃ env, run p {} 0 p.ops.toList = .ok env ∧ ∀ s ∈ env.slots, s.outstanding = false := by
  unfold validate at ok
  cases h : header p <;> simp only [h, Bind.bind, Except.bind] at ok <;> try contradiction
  cases eq : run p {} 0 p.ops.toList with
  | ok env =>
    refine ⟨env, rfl, Array.findIdx?_eq_none_iff.mp ?_⟩
    cases types : p.siteTypes <;> simp only [eq, types, finished] at ok <;> try contradiction
    split at ok <;> first | assumption | contradiction
  | error => simp [eq] at ok

end Check

@[expose] def Op.event? : Op → Option Event
  | .memory (.lend ..) => some .start
  | .memory (.reclaim ..) => some .complete
  | .spawn .. | .exchange .. | .memory (.launch ..) | .memory (.stencil ..) | .memory (.borrow ..) => some .start
  | .wait .. | .memory (.awaitTask ..) | .memory (.close ..) => some .complete
  | _ => none

@[expose] def Program.lifecycle (p : Program) : List Event :=
  .init :: (p.ops.toList.filterMap Op.event? ++ [.drain, .finalize, .close])

/-- Static admission before the MPI world size is known. These proofs are
    erased by Lean. The wire format carries only the versioned numeric IR. -/
structure CheckedProgram where
  program : Program
  verified : Check.validate program = .ok ()
  shutdown : World.trace .cold program.lifecycle = some .closed

/-- A checked image always supplies the site types needed at binding. -/
theorem CheckedProgram.typed (p : CheckedProgram) :
    ∃ types, p.program.siteTypes = .ok types := by
  obtain ⟨_, replay, _⟩ := Check.validate_run p.verified
  cases types : p.program.siteTypes with
  | ok t => exact ⟨t, rfl⟩
  | error =>
    have ok := p.verified
    unfold Check.validate at ok
    cases h : Check.header p.program <;> simp [h, replay, types, Bind.bind, Except.bind] at ok

def Program.check (p : Program) : Except String CheckedProgram :=
  match h : Check.validate p with
  | .error reason => .error reason
  | .ok () =>
    if done : World.trace .cold p.lifecycle = some .closed then
      .ok ⟨p, h, done⟩
    else .error "invalid program lifecycle"

theorem Program.checked_eq {p : Program} {checked : CheckedProgram}
    (ok : p.check = .ok checked) : checked.program = p := by
  unfold Program.check at ok
  split at ok <;> try contradiction
  split at ok <;> cases ok
  rfl

theorem CheckedProgram.recheck (p : CheckedProgram) : p.program.check = .ok p := by
  cases p with
  | mk raw ok done =>
    unfold Program.check
    split <;> simp_all

def Program.needsV9 (p : Program) : Bool := Id.run do
  if p.workers.any Worker.needsV9 then return true
  let mut windowResult := false
  for op in p.ops do
    if op matches .memory (.lend ..) then return true
    if let .memory (.borrow _ w) := op then
      if w.view.ty.isFloat && w.right.group?.isSome then return true
    if let .memory (.stencil _ _ _ s) := op then
      if !s.args.isEmpty then return true
    if windowResult && (op matches .broadcast ..) then return true
    windowResult := op matches .memory (.sum ..)
  return false

namespace CheckedProgram

open Lean

/-- Launch options are agreed at MPI startup and recorded in the canonical
    trace image. Compiling a source file leaves these options unbound. -/
def configure (p : CheckedProgram) (placement hostLimit disabled : Option String) :
    Except String CheckedProgram := do
  let policy ← Launch.parse placement hostLimit disabled
  if policy == {} then return p
  ({ p.program with launch? := some policy } : Program).check

/-- Bump on changes to the embedded program or native adapter ABI. -/
def imageVersion : Nat := 9

private def encodeAt (p : CheckedProgram) (version : Nat) : String :=
  (Json.mkObj [("version", toJson version), ("program", toJson p.program)]).compress

def encode (p : CheckedProgram) : String := p.encodeAt imageVersion

/-- Rechecked on input and upgraded before specialization. -/
def imageV8 (p : CheckedProgram) : String := p.encodeAt 8

/-- Before worker and orchestration control flow. Offline replay only. -/
def imageV7 (p : CheckedProgram) : String := p.encodeAt 7

/-- Before range callbacks and the new language operations. Offline replay only. -/
def imageV6 (p : CheckedProgram) : String := p.encodeAt 6

/-- Before typed workers and floating-point fields. Offline replay only. -/
def imageV5 (p : CheckedProgram) : String := p.encodeAt 5

/-- Before size-based Window routing and the new instructions. -/
def imageV4 (p : CheckedProgram) : String := p.encodeAt 4

/-- Only used to compare archived, pre-grid captures. -/
def imageV3 (p : CheckedProgram) : String := p.encodeAt 3

/-- The Window records and numeric program schema of adapter 2 are
    unchanged. Old images are supported only for offline Window replay. -/
def windowImageV2 (p : CheckedProgram) : String :=
  let legacy := Json.mkObj [("layout", toJson p.program.layout),
    ("workers", toJson p.program.workers), ("ops", toJson p.program.ops)]
  (Json.mkObj [("version", toJson 2), ("program", legacy)]).compress

def decodeVersioned (text : String) : Except String (CheckedProgram × Nat) := do
  let json ← Json.parse text
  let version ← (json.getObjValAs? Nat "version").mapError fun _ => "missing or invalid LLVOS image version"
  unless version == imageVersion || version == 8 do throw s!"unsupported LLVOS image version {version}"
  let p ← json.getObjValAs? Program "program"
  if version == 8 && p.needsV9 then throw "program requires LLVOS image version 9"
  return (← p.check, version)

def decode (text : String) : Except String CheckedProgram :=
  (decodeVersioned text).map Prod.fst

end CheckedProgram
end LLVOS
