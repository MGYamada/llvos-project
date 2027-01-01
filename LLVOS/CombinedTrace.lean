module

public import LLVOS.Protocol.VerifyTrace
public import LLVOS.Window.VerifyTrace

public section

/-! Relate the observed process fields to the snapshots actually taken
    by window.add in the same launch. Keep physical rank and logical PID
    in the key, including when two contributions have equal values. -/

namespace LLVOS.CombinedTrace

open Protocol.Native
variable {p : CheckedProgram} {n : Nat}

structure Use where
  step : Nat
  handle : Nat
  users : Target
  field : Nat
  kind : String

private def source (field : Nat) : Op → Option String
  | .broadcast id .. | .fieldAdd id .. | .fpField id .. | .exchange id .. | .spawn id ..
  | .memory (.shardSum _ id) => if id == field then some "published" else none
  | .reduce id _ | .fpReduce id .. | .reduceMax id .. => if id == field then some "root" else none
  | _ => none

/-- Only values crossing from a process field into the Window protocol.
    Literals, builtins and read-window reductions are internal to Window replay. -/
def uses (p : CheckedProgram) : List Use :=
  (List.range p.program.ops.size).flatMap fun step =>
    match (p.program.ops[step]? : Option Op) with
    | some (.memory (.add id users (.field field))) =>
      p.program.ops.toList.filterMap fun op =>
        (source field op).map fun kind => ⟨step, id, users, field, kind⟩
    | _ => []

def snapshots (events : Fin n → Trace) (step handle : Nat) : List Located :=
  (List.finRange n).flatMap fun r => (events r).toList.filterMap fun e => do
    let x ← Window.Native.issue? e
    guard (x.key.1 == step && x.handle == handle)
    return (r.val, x.key.2, x.value)

def Linked (p : CheckedProgram) (protocol windows : Fin n → Trace) : Prop :=
  ∀ x ∈ uses p, (snapshots windows x.step x.handle).Perm
    ((located protocol x.kind x.field).filter fun item => x.users.includes item.2.1)

private instance (p : CheckedProgram) (protocol windows : Fin n → Trace) : Decidable (Linked p protocol windows) := by
  unfold Linked
  infer_instance

def checkLinks (p : CheckedProgram) (protocol windows : Fin n → Trace) :
    Except String (PLift (Linked p protocol windows)) :=
  if ok : Linked p protocol windows then .ok ⟨ok⟩
  else .error "Window contributions disagree with the published process fields"

structure Run (p : CheckedProgram) (n : Nat) where
  protocol : Protocol.Native.Run p n
  windows : Window.Native.Run p n
  launch : protocol.id = windows.id
  domains : protocol.domains = windows.domains
  linked : Linked p protocol.events windows.events

theorem Run.samePlan (run : Run p n) : run.protocol.evidence.plan = run.windows.evidence.plan :=
  Except.ok.inj (run.protocol.evidence.bound.symm.trans run.windows.evidence.bound)

private theorem Run.field (run : Run p n) {i step handle field : Nat} {users : Target}
    {op : Op} {kind : String} (producer : p.program.ops[i]? = some op)
    (published : source field op = some kind)
    (consumer : p.program.ops[step]? = some (.memory (.add handle users (.field field)))) :
    (snapshots run.windows.events step handle).Perm
      ((located run.protocol.events kind field).filter fun item => users.includes item.2.1) := by
  apply run.linked ⟨step, handle, users, field, kind⟩
  apply List.mem_flatMap.mpr
  refine ⟨step, List.mem_range.mpr (Array.getElem?_eq_some_iff.mp consumer).choose, ?_⟩
  rw [consumer]
  apply List.mem_filterMap.mpr
  rw [← Array.getElem?_toList] at producer
  exact ⟨op, List.mem_of_getElem? producer, by simp [published]⟩

/-- A window that borrows an exchange result takes precisely the values
    from the requested neighbors, restricted to its logical participants. -/
theorem Run.exchange_add (run : Run p n) {i step handle ticket src : Nat} {users dir}
    (ex : p.program.ops[i]? = some (.exchange ticket src dir))
    (add : p.program.ops[step]? = some (.memory (.add handle users (.field ticket)))) :
    ∃ flow, (Protocol.ports n p.program.layout).map (· dir) = some flow ∧
      (snapshots run.windows.events step handle).Perm
        ((((Protocol.system n p.program.layout).nodes.list ()).map fun y =>
          (routed run.protocol.evidence.plan.transport flow run.protocol.evidence.inputs src y).result).filter
            fun item => users.includes item.2.1) := by
  obtain ⟨flow, tx, port, _⟩ := run.protocol.evidence.exchange ex
  have delivered : delivered run.protocol.evidence.plan run.protocol.evidence.inputs
      run.protocol.events ticket src flow :=
    run.protocol.evidence.accounted.steps _ (List.mem_of_getElem? tx)
  have link := run.field (kind := "published") ex (by simp [source]) add
  have values := delivered.2.1.trans (delivered.1.map Arrival.result)
  rw [List.map_map] at values
  exact ⟨flow, port, link.trans (values.filter _)⟩

/-- A contribution borrowed from a reduction is the single logical
    sum at the physical rank that owns PID zero. -/
theorem Run.reduce_add (run : Run p n) {i step handle dest src : Nat}
    (red : p.program.ops[i]? = some (.reduce dest src))
    (add : p.program.ops[step]? = some (.memory (.add handle (.one 0) (.field dest)))) :
    ∃ root, run.protocol.evidence.plan.transport.index root = 0 ∧
      snapshots run.windows.events step handle =
        [(run.protocol.evidence.plan.transport.rank root, 0,
          logicalSum run.protocol.evidence.plan run.protocol.evidence.inputs src)] := by
  obtain ⟨root, _, zero, _, value, _⟩ := run.protocol.evidence.reduce red
  have link := run.field (kind := "root") red (by simp [source]) add
  rw [value] at link
  exact ⟨root, zero, by simpa [Target.includes] using link⟩

def combine (protocol : Protocol.Native.Run p n) (windows : Window.Native.Run p n) : IO (Run p n) := do
  let .isTrue launch := decEq protocol.id windows.id
    | throw (IO.userError "protocol and Window traces belong to different runs")
  let .isTrue domains := decEq protocol.domains windows.domains
    | throw (IO.userError "protocol and Window traces have different domain maps")
  let links ← IO.ofExcept (checkLinks p protocol.events windows.events)
  return ⟨protocol, windows, launch, domains, links.down⟩

def readRun (p : CheckedProgram) (n : Nat) (directory : System.FilePath) : IO (Run p n) := do
  combine (← Protocol.Native.readRun p n directory)
    (← Window.Native.readRun p n directory)

def verifyDirectory (p : CheckedProgram) (n : Nat) (directory : System.FilePath) : IO String := do
  let run ← readRun p n directory
  let fields := uses p
  let values := (fields.map fun x => (snapshots run.windows.events x.step x.handle).length).sum
  let label := if fields.length == 1 then "field use" else "field uses"
  return s!"verified both protocols on {n} ranks, {fields.length} {label}, {values} linked snapshots"

end LLVOS.CombinedTrace
