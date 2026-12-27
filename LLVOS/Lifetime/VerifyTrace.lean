module

public import LLVOS.Lifetime.Replay

public section

namespace LLVOS.Lifetime

variable {p : CheckedProgram} {n : Nat} {domains : Array Nat}
  {actual : Fin n → Trace} {result : Outcome} {version : Nat}

/-- Success requires the very plan and checked schedule for this image.
    A vote against entering user code can occur before binding succeeds. -/
structure Bound (p : CheckedProgram) (n : Nat) (domains : Array Nat)
    (version := CheckedProgram.imageVersion) where
  plan : Protocol.Plan (Protocol.system n p.program.layout) n
  schedule : Window.Schedule plan.transport p.program.ops
  bound : Protocol.bind p n = .ok plan
  planned : ∃ commands, Storage.commands p plan.transport domains version = .ok (commands, schedule)

@[expose] def Scenario (p : CheckedProgram) (n : Nat) (domains : Array Nat) (version : Nat) :
    Outcome → Type
  | .success => Bound p n domains version
  | .rejected => Unit

def scenario (p : CheckedProgram) (n : Nat) (domains : Array Nat) (result : Outcome)
    (version := CheckedProgram.imageVersion) : Except String (Scenario p n domains version result) :=
  match result with
  | .rejected => .ok ()
  | .success => do
    match bound : Protocol.bind p n with
    | .error why => throw why
    | .ok plan =>
      match planned : Storage.commands p plan.transport domains version with
      | .error why => throw why
      | .ok (cmds, s) => return Bound.mk plan s bound ⟨cmds, planned⟩

def rankBody : (result : Outcome) → Scenario p n domains version result → Fin n → Except String Trace
  | .success, compiled, r =>
    let c : Bound p n domains version := compiled
    body c.plan c.schedule r p.program.policy.hostLimit.isSome
  | .rejected, _, _ => .ok rejected

def expected (program : Scenario p n domains version result) (r : Fin n) (prep : Preparation) :
    Except String Trace := do
  let user ← rankBody result program r
  return beginRun domains r prep result ++ user ++ endRun domains prep.engine

@[expose] def votes (t : Trace) : List (Nat × Nat) :=
  t.toList.filterMap fun e => do
    guard (e.kind == "ready")
    let [a, b] := e.args.toList | none
    return (a, b)

@[expose] def Outcome.flag : Outcome → Nat
  | .success => 1
  | .rejected => 0

@[expose] def suffix (jit : Bool) : List Record :=
  [⟨"finalize", 0, 0, #[1, 1, jit.toNat]⟩, ⟨"finalized", 0, 0, #[1]⟩] ++
    if jit then [⟨"jit-free", 0, 0, #[]⟩] else []

@[expose] def before (t : Trace) := t.toList.takeWhile (·.kind != "finalize")

structure Verified (p : CheckedProgram) (result : Outcome) (t : Trace) (prep : Preparation) : Prop
    extends Safe p result t where
  recorded : preparation t = .ok prep
  vote : votes t = [(prep.ready.toNat, result.flag)]
  engine : prep.ready = true → prep.engine = true
  stop : t.toList = before t ++ suffix prep.engine

private def verify (p : CheckedProgram) (result : Outcome) (t : Trace) (prep : Preparation) :
    Except String (PLift (Verified p result t prep)) := do
  let safety ← check p result t
  match h : preparation t with
  | .error why => throw why
  | .ok v =>
    if he : v = prep then
      if vote : votes t = [(prep.ready.toNat, result.flag)] then
        if engine : prep.ready = true → prep.engine = true then
          if stop : t.toList = before t ++ suffix prep.engine then
            return ⟨⟨safety.down, he ▸ h, vote, engine, stop⟩⟩
          else throw "invalid finalization or JIT shutdown suffix"
        else throw "ready without a live JIT"
      else throw "unexpected preparation result"
    else throw "preparation observation changed"

@[expose] def unanimous (prep : Fin n → Preparation) := (List.finRange n).all fun r => (prep r).ready

structure CheckedTrace (p : CheckedProgram) (result : Outcome) (domains : Array Nat)
    (actual : Fin n → Trace) (version := CheckedProgram.imageVersion) where
  program : Scenario p n domains version result
  prep : Fin n → Preparation
  decision : unanimous prep = (result == .success)
  matchesPlan : ∀ r, expected program r (prep r) = .ok (stable (actual r))
  safe : ∀ r, Verified p result (actual r) (prep r)

private def verifyRanks (p : CheckedProgram) (result : Outcome)
    (actual : Fin n → Trace) (prep : Fin n → Preparation) (rs : List (Fin n)) :
    Except String (PLift (∀ r ∈ rs, Verified p result (actual r) (prep r))) :=
  match rs with
  | [] => .ok ⟨by simp⟩
  | r :: rest => do
    let head ← (verify p result (actual r) (prep r)).mapError fun why => s!"rank {r.val} {why}"
    let tail ← verifyRanks p result actual prep rest
    return ⟨by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact head.down
      · exact tail.down _ ha⟩

def certify (p : CheckedProgram) (result : Outcome) (domains : Array Nat)
    (actual : Fin n → Trace) (version := CheckedProgram.imageVersion) :
    Except String (CheckedTrace p result domains actual version) := do
  unless 0 < n && n ≤ 2147483647 do throw "invalid MPI world size"
  RankTrace.checkDomains p.program.needsDomains n domains
  let program ← scenario p n domains result version
  let states ← (List.finRange n).mapM fun r =>
    (preparation (actual r)).mapError fun why => s!"rank {r.val} {why}"
  let .isTrue len := decEq states.length n | throw "missing readiness records"
  let prep := fun r : Fin n => states[r.val]'(by omega)
  if decision : unanimous prep = (result == .success) then
    let same ← RankTrace.compareRanks (fun r => expected program r (prep r)) (stable ∘ actual)
    let allRanks ← verifyRanks p result actual prep (List.finRange n)
    return ⟨program, prep, decision, same.down, fun r => allRanks.down r (List.mem_finRange r)⟩
  else throw "local votes disagree with the requested launch outcome"

structure Run (p : CheckedProgram) (n : Nat) (result : Outcome) extends RankTrace.Family n where
  evidence : CheckedTrace p result domains events id.version

def readRun (p : CheckedProgram) (n : Nat) (directory : System.FilePath)
    (result := Outcome.success) : IO (Run p n result) := do
  let family ← RankTrace.readFamily p n .lifetime directory
  return ⟨family, ← IO.ofExcept (certify p result family.domains family.events family.id.version)⟩

def verifyDirectory (p : CheckedProgram) (n : Nat) (directory : System.FilePath)
    (result := Outcome.success) : IO String := do
  let run ← readRun p n directory result
  let mut total := 0
  let mut acquired := 0
  let mut requests := 0
  let mut finalized := 0
  for r in List.finRange n do
    let t := run.events r
    total := total + t.size
    acquired := acquired + ((changes t).filterMap takeKey).length
    requests := requests + t.toList.countP (fun e => e.kind == "request" || e.kind == "fp-request")
    finalized := finalized + t.toList.countP (·.kind == "finalized")
  let status := if result == .success then "success" else "coordinated rejection"
  return s!"verified {status} on {n} ranks, {total} events, {acquired} resources, " ++
    s!"{requests} requests, {finalized} finalizations"

end LLVOS.Lifetime
