module

public import LLVOS.Protocol.FPReduction

public section

namespace LLVOS.Protocol.Native

variable {p : CheckedProgram} {n : Nat} {actual : Fin n → Trace}

/-- The evidence is indexed by the original program and the observed
    rank streams. Its placement and reference fields cannot be supplied
    independently by the caller. -/
structure CheckedTrace (p : CheckedProgram) {n : Nat} (actual : Fin n → Trace) where
  plan : Plan (system n p.program.layout) n
  inputs : Inputs
  bound : bind p n = .ok plan
  interpreted : Reference.protocolInputs p n = .ok inputs
  matchesPlan : Matches plan inputs actual
  aligned : Aligned plan actual
  accounted : Accounted plan inputs actual

def certify (p : CheckedProgram) {n : Nat} (actual : Fin n → Trace) :
    Except String (CheckedTrace p actual) := do
  match bound : bind p n with
  | .error reason => throw reason
  | .ok plan =>
    match interpreted : Reference.protocolInputs p n with
    | .error reason => throw reason
    | .ok inputs =>
      let replay ← compareRun plan inputs actual
      let links ← checkAlignment plan actual
      let fields ← checkFields plan inputs actual
      return ⟨plan, inputs, bound, interpreted, replay.down, links.down, fields.down⟩

private theorem CheckedTrace.atStep (run : CheckedTrace p actual) {step : Nat} {op : Op}
    (src : p.program.ops[step]? = some op) :
    ∃ x, run.plan.steps[step]? = some x ∧ x.erase = op := by
  have h := congrArg (fun xs => xs[step]?) (erase_bind p run.plan run.bound)
  rw [List.getElem?_map, Array.getElem?_toList, src] at h
  exact Option.map_eq_some_iff.mp h

/-- From a source exchange to the original FinSystem predecessor and the
    observed publication of exactly one value per destination. -/
theorem CheckedTrace.exchange (run : CheckedTrace p actual)
    {step ticket src : Nat} {dir : Direction}
    (op : p.program.ops[step]? = some (.exchange ticket src dir)) :
    ∃ flow, run.plan.steps[step]? = some (.exchange ticket src dir flow) ∧
      (ports n p.program.layout).map (· dir) = some flow ∧
      ∀ y, ExchangeAt run.plan run.inputs actual ticket src flow y := by
  obtain ⟨x, hx, he⟩ := run.atStep op
  cases x with
  | exchange _ _ _ flow =>
    cases he
    have ex := List.mem_of_getElem? hx
    exact ⟨flow, hx, exchange_bind p run.plan run.bound ex, run.accounted.exchange ex⟩
  | world c => cases c <;> cases he
  | _ => cases he

/-- Every wait publishes exactly the requested logical members. Each
    rank contributes its actual local size and observes the global size. -/
theorem CheckedTrace.wait (run : CheckedTrace p actual)
    {step ticket : Nat} {members : Target} {dest : Option Nat}
    (op : p.program.ops[step]? = some (.wait ticket members dest)) :
    ((located actual "published" ticket).map fun x => x.2.1).Perm
      ((ids run.plan).filter members.includes) ∧
    ∀ r, joins (actual r) ticket =
      [((entries (actual r) "published" ticket).length, (joinCounts actual ticket).sum)] := by
  obtain ⟨x, hx, he⟩ := run.atStep op
  cases x with
  | world c =>
    cases c with
    | join =>
      cases he
      have hs := List.mem_of_getElem? hx
      exact ⟨run.accounted.members hs, run.accounted.join_sum hs⟩
    | sum | broadcast => cases he
  | _ => cases he

/-- At each pointwise addition, each physical rank publishes exactly its
    own PID-wise sums of the observed operands. Idle ranks publish none. -/
theorem CheckedTrace.fieldAdd (run : CheckedTrace p actual) {step dest left right : Nat}
    (op : p.program.ops[step]? = some (.fieldAdd dest left right)) :
    added run.plan run.inputs actual dest left right := by
  obtain ⟨x, hx, he⟩ := run.atStep op
  cases x with
  | fieldAdd =>
    cases he
    exact run.accounted.steps _ (List.mem_of_getElem? hx)
  | world c => cases c <;> cases he
  | _ => cases he

/-- Every PID-wise floating-point operation is accounted for using both
    observed publications and the logical operands at that same PID. -/
theorem CheckedTrace.fpField (run : CheckedTrace p actual)
    {step dest left right : Nat} {ty : ScalarType} {op : FieldOp}
    (src : p.program.ops[step]? = some (.fpField dest left right ty op)) :
    fpMapped run.plan run.inputs actual dest left right ty op ∧
    ∀ r, entries (actual r) "published" dest = (fiber run.plan r).map fun pid =>
      (pid, op.eval ty (valueAt run.inputs left pid) (valueAt run.inputs right pid)) := by
  obtain ⟨x, hx, he⟩ := run.atStep src
  cases x with
  | fpField =>
    cases he
    have hs := List.mem_of_getElem? hx
    exact ⟨run.accounted.steps _ hs, run.accounted.fp_field hs⟩
  | world c => cases c <;> cases he
  | _ => cases he

/-- Source publication, term coverage, ordered intermediate additions and
    the unique root all refer to the same checked instruction. -/
theorem CheckedTrace.fpReduce (run : CheckedTrace p actual)
    {step dest src : Nat} {ty : ScalarType}
    (op : p.program.ops[step]? = some (.fpReduce dest src ty)) :
    FPReduction run.plan run.inputs actual dest src ty := by
  obtain ⟨x, hx, he⟩ := run.atStep op
  cases x with
  | fpReduce =>
    cases he
    exact run.accounted.fp_reduction (List.mem_of_getElem? hx)
  | world c => cases c <;> cases he
  | _ => cases he

/-- Identical observed leaves in PID order give bit-identical answers
    even when the program images, placements or world sizes differ. -/
theorem CheckedTrace.fpReduce_eq {q : CheckedProgram} {m : Nat} {other : Fin m → Trace}
    (a : CheckedTrace p actual) (b : CheckedTrace q other)
    {i j dest src dest' src' : Nat} {ty : ScalarType}
    (op : p.program.ops[i]? = some (.fpReduce dest src ty))
    (op' : q.program.ops[j]? = some (.fpReduce dest' src' ty))
    (same : fpObserved actual src = fpObserved other src') :
    (located actual "root" dest).map Prod.snd = (located other "root" dest').map Prod.snd := by
  obtain ⟨_, _, _, lhs, left, _⟩ := (a.fpReduce op).root
  obtain ⟨_, _, _, rhs, right, _⟩ := (b.fpReduce op').root
  rw [same, rhs] at lhs
  cases lhs
  rw [left, right]
  rfl

/-- Every PID contributes once at the checked input site. Only the rank
    owning logical zero publishes the modular sum of the logical field. -/
theorem CheckedTrace.reduce (run : CheckedTrace p actual) {step dest src : Nat}
    (op : p.program.ops[step]? = some (.reduce dest src)) :
    ∃ root, run.plan.steps[step]? = some (.world (.sum dest src root)) ∧
      run.plan.transport.index root = 0 ∧
      (∀ x, ((contributors actual dest).map Prod.fst).count (run.plan.transport.index x) = 1) ∧
      located actual "root" dest =
        [(run.plan.transport.rank root, 0, logicalSum run.plan run.inputs src)] ∧
      run.inputs.lookup dest 0 = some (logicalSum run.plan run.inputs src) := by
  obtain ⟨x, hx, he⟩ := run.atStep op
  cases x with
  | world c =>
    cases c with
    | join | broadcast => cases he
    | sum _ _ root =>
      cases he
      have hs := List.mem_of_getElem? hx
      obtain ⟨observed, reference, zero⟩ := run.accounted.reduction hs
      exact ⟨root, hx, zero, run.accounted.once hs, observed, reference⟩
  | _ => cases he

theorem CheckedTrace.broadcast (run : CheckedTrace p actual) {step dest src : Nat}
    (op : p.program.ops[step]? = some (.broadcast dest src)) :
    ∃ root, replicated run.plan run.inputs actual dest src root := by
  obtain ⟨x, hx, he⟩ := run.atStep op
  cases x with
  | world c =>
    cases c with
    | broadcast _ _ root =>
      cases he
      exact ⟨root, run.accounted.steps _ (List.mem_of_getElem? hx)⟩
    | _ => cases he
  | _ => cases he

/-- A checked reduction of an exchange folds each real sender and one
    zero for each missing input. Full ports recover the original sum. -/
theorem CheckedTrace.exchange_reduce (run : CheckedTrace p actual)
    {issued reduced ticket src dest : Nat} {dir : Direction}
    (tx : p.program.ops[issued]? = some (.exchange ticket src dir))
    (sum : p.program.ops[reduced]? = some (.reduce dest ticket)) :
    ∃ flow root, (ports n p.program.layout).map (· dir) = some flow ∧
      run.plan.transport.index root = 0 ∧
      ((contributors actual dest).map Prod.snd).Perm (exchangeValues run.plan run.inputs src flow) ∧
      located actual "root" dest = [(run.plan.transport.rank root, 0,
        CoTangent.pullbackCopy (exchangeValues run.plan run.inputs src flow))] ∧
      ((∀ x, (flow.target x).isSome) →
        located actual "root" dest = [(run.plan.transport.rank root, 0, logicalSum run.plan run.inputs src)]) := by
  obtain ⟨flow, posted, port, _⟩ := run.exchange tx
  obtain ⟨root, folded, zero, _⟩ := run.reduce sum
  have ex := List.mem_of_getElem? posted
  have red := List.mem_of_getElem? folded
  have result := run.accounted.exchange_reduce ex red
  refine ⟨flow, root, port, zero, run.accounted.exchange_terms ex red, result, ?_⟩
  intro full
  rw [exchangeValues_full _ _ _ _ full] at result
  exact result

structure Run (p : CheckedProgram) (n : Nat) extends RankTrace.Family n where
  evidence : CheckedTrace p events

def readRun (p : CheckedProgram) (n : Nat) (directory : System.FilePath) : IO (Run p n) := do
  let family ← RankTrace.readFamily p n .protocol directory
  IO.ofExcept (RankTrace.checkDomains p.program.needsDomains n family.domains)
  return ⟨family, ← IO.ofExcept (certify p family.events)⟩

def verifyDirectory (p : CheckedProgram) (n : Nat) (directory : System.FilePath) : IO String := do
  let run ← readRun p n directory
  let mut total := 0
  let mut copies := 0
  let mut messages := 0
  let mut joins := 0
  let mut reductions := 0
  let mut terms := 0
  for r in List.finRange n do
    let t := run.events r
    total := total + t.size
    for e in t do
      match e.kind with
      | "copy" => copies := copies + 1
      | "received" | "fp-received" => messages := messages + 1
      | "join" => joins := joins + 1
      | "reduce" => reductions := reductions + 1
      | "term" | "fp-term" => terms := terms + 1
      | _ => pure ()
  return s!"verified {n} ranks, {total} events, {copies} local copies, {messages} messages, " ++
    s!"{joins} joins, {reductions} MPI_Reduce calls, {terms} terms"

end LLVOS.Protocol.Native
