module

public import LLVOS.CombinedTrace
public import LLVOS.Lifetime.Refinement

public section

/-! Bind the three optional observations of one launch. The process and
    Window streams record data at consumption. The resource stream records
    physical creation and destruction, including earlier MPI progress. -/

namespace LLVOS.CombinedTrace

open RankTrace (Trace)
variable {p : CheckedProgram} {n : Nat}

def processCall (e : RankTrace.Event) : Option RankTrace.Event :=
  match e.kind, e.args.toList with
  | "exchange", src :: _ => some { e with args := #[src] }
  | "irecv", _ :: _ :: _ :: _ :: peer :: _ => some { e with args := #[peer] }
  | "isend", _ :: _ :: _ :: _ :: peer :: _ => some { e with args := #[peer] }
  | "wait", _ | "join", _ => some { e with args := #[] }
  | "fp-stage", [_, _, stride, recv, send, _] =>
    some { e with args := #[stride, recv, send] }
  | "fp-irecv", [stride, _, _, peer, _, _, _, slot] =>
    some { e with kind := "fp-request", args := #[stride, slot, 0, peer] }
  | "fp-isend", [stride, _, _, peer, _, _, _, slot, _] =>
    some { e with kind := "fp-request", args := #[stride, slot, 1, peer] }
  | "fp-completed", [stride, count] =>
    some { e with kind := "fp-retired", args := #[stride, count, count] }
  | _, _ => none

def processLease (e : RankTrace.Event) : Option RankTrace.Event :=
  match e.kind, e.args.toList with
  | "read-loan", [src, _] => some { e with kind := "exchange", args := #[src] }
  | "request", [_, send, peer] =>
    some { e with kind := if send == 1 then "isend" else "irecv", args := #[peer] }
  | "waiting", _ => some { e with kind := "wait" }
  | "waited", _ => some { e with kind := "join" }
  | "fp-stage", _ | "fp-request", _ | "fp-retired", _ => some e
  | _, _ => none

def consumed (t : Trace) : List (Nat × Nat) :=
  t.toList.filterMap fun e => match e.kind, e.args.toList with
    | "completed", [_, count] => some (e.handle, count)
    | _, _ => none

def retired (t : Trace) : List (Nat × Nat) :=
  t.toList.filterMap fun e => match e.kind, e.args.toList with
    | "retired", [count, _, _] => some (e.handle, count)
    | _, _ => none

def windowCall (e : RankTrace.Event) : Option RankTrace.Event :=
  match e.kind, e.args.toList with
  | "open", [region, _, _, mode, group, _, _] => some { e with args := #[region, mode, group] }
  | "slice-open", [region, mode, group, _, _] =>
    some { e with kind := "open", args := #[region, mode, group] }
  | "create", [_, bytes, unit] => some { e with args := #[bytes, unit] }
  | "barrier", _ => some { e with args := #[] }
  | "fence-open", _ | "fence-close", _ | "free", _ | "ack", _ => some e
  | _, _ => none

def windowLease (e : RankTrace.Event) : Option RankTrace.Event :=
  match e.kind, e.args.toList with
  | "window", _ => some { e with kind := "open" }
  | "rma-open", _ => some { e with kind := "create" }
  | "epoch-start", _ => some { e with kind := "fence-open" }
  | "epoch-end", _ => some { e with kind := "fence-close" }
  | "rma-free", _ => some { e with kind := "free", args := #[] }
  | "committed", [1, applied, ack] => some { e with kind := "ack", args := #[applied, ack] }
  | "domain-sync", [region] =>
    -- Allocation and task synchronization use the region itself.
    if e.handle == region then none else some { e with kind := "barrier", args := #[] }
  | _, _ => none

def windowCloses (t : Trace) : List RankTrace.Event :=
  t.toList.filterMap fun e => match e.kind with
    | "close" => some e
    | "slice-wait" => some { e with kind := "close" }
    | _ => none

/-- Exchange consumption can reorder progress. Butterfly completions must
    agree in order within the exact stage, including the count of cleared
    slots. Logical close precedes its MPI actions in the Window stream and
    follows them in the lifetime stream. -/
structure ResourceLinks (protocol windows life : Trace) : Prop where
  posts : protocol.toList.filterMap processCall = life.toList.filterMap processLease
  completions : (consumed protocol).Perm (retired life)
  controls : windows.toList.filterMap windowCall = life.toList.filterMap windowLease
  closes : windowCloses windows =
    (life.toList.filter (·.kind == "closed-window")).map (fun e => {e with kind := "close"})

def checkResources (protocol windows life : Trace) :
    Except String (PLift (ResourceLinks protocol windows life)) := do
  if posts : protocol.toList.filterMap processCall = life.toList.filterMap processLease then
    if done : (consumed protocol).Perm (retired life) then
      if controls : windows.toList.filterMap windowCall = life.toList.filterMap windowLease then
        if closes : windowCloses windows =
            (life.toList.filter (·.kind == "closed-window")).map (fun e => {e with kind := "close"}) then
          return ⟨⟨posts, done, controls, closes⟩⟩
        else throw "Window closes disagree with lifetime trace"
      else throw "Window controls disagree with lifetime trace"
    else throw "consumed and retired MPI requests disagree"
  else throw "exchange posts, waits or butterfly stages disagree with lifetime trace"

structure FullRun (p : CheckedProgram) (n : Nat) extends Run p n where
  lifetime : Lifetime.Run p n .success
  sameLaunch : protocol.id = lifetime.id
  sameDomains : protocol.domains = lifetime.domains
  resources : ∀ r, ResourceLinks (protocol.events r) (windows.events r) (lifetime.events r)

theorem FullRun.samePlan (run : FullRun p n) :
    let compiled : Lifetime.Bound p n run.lifetime.domains run.lifetime.id.version :=
      run.lifetime.evidence.program
    run.protocol.evidence.plan = compiled.plan :=
  Except.ok.inj (run.protocol.evidence.bound.symm.trans
    (Lifetime.Bound.bound run.lifetime.evidence.program))

private theorem schedule_unique {d d' : Array Nat} {actual : Fin n → Trace}
    {v v' : Nat} (w : Window.Native.CheckedTrace p d actual v)
    (b : Lifetime.Bound p n d' v') (same : d = d') (versions : v = v') :
    HEq w.schedule b.schedule := by
  subst v'
  obtain ⟨plan, schedule, _, bound, ⟨cmds, hw⟩, _⟩ := w
  obtain ⟨other, second, bind, ⟨cmds', hb⟩⟩ := b
  subst d'
  cases Except.ok.inj (bound.symm.trans bind)
  cases Except.ok.inj (hw.symm.trans hb)
  rfl

theorem FullRun.sameSchedule (run : FullRun p n) :
    let compiled : Lifetime.Bound p n run.lifetime.domains run.lifetime.id.version :=
      run.lifetime.evidence.program
    HEq run.windows.evidence.schedule compiled.schedule :=
  schedule_unique run.windows.evidence run.lifetime.evidence.program
    (run.domains.symm.trans run.sameDomains)
    (congrArg RankTrace.LaunchId.version (run.launch.symm.trans run.sameLaunch))

private def linkRanks (run : Run p n) (life : Lifetime.Run p n .success) (rs : List (Fin n)) :
    Except String (PLift (∀ r ∈ rs, ResourceLinks (run.protocol.events r)
      (run.windows.events r) (life.events r))) :=
  match rs with
  | [] => .ok ⟨by simp⟩
  | r :: rest => do
    let h ← (checkResources (run.protocol.events r) (run.windows.events r)
      (life.events r)).mapError fun msg => s!"rank {r.val} {msg}"
    let tail ← linkRanks run life rest
    return ⟨by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.down
      · exact tail.down _ ha⟩

def withLifetime (run : Run p n) (life : Lifetime.Run p n .success) : IO (FullRun p n) := do
  let .isTrue same := decEq run.protocol.id life.id
    | throw (IO.userError "protocol and lifetime traces belong to different runs")
  let .isTrue domains := decEq run.protocol.domains life.domains
    | throw (IO.userError "protocol and lifetime traces have different domain maps")
  let links ← IO.ofExcept (linkRanks run life (List.finRange n))
  return ⟨run, life, same, domains, fun r => links.down r (List.mem_finRange r)⟩

def readFullRun (p : CheckedProgram) (n : Nat) (directory : System.FilePath) : IO (FullRun p n) := do
  withLifetime (← readRun p n directory) (← Lifetime.readRun p n directory)

def verifyFullDirectory (p : CheckedProgram) (n : Nat) (directory : System.FilePath) : IO String := do
  let run ← readFullRun p n directory
  let batches := ((List.finRange n).map fun r =>
    (run.lifetime.events r).toList.countP fun e => e.kind == "retired" || e.kind == "fp-retired").sum
  return s!"verified both protocols and lifetimes on {n} ranks, {batches} completed request batches"

end LLVOS.CombinedTrace
