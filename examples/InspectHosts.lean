import LLVOS

open LLVOS

/-! Replay the three-rank mixed case. Keep kernel identifiers private and
    report the actual ranks, logical PIDs and reduction partials by host. -/

example {p : CheckedProgram} {n : Nat} (run : Host.Run p n) (a b : Fin n)
    (remote : (run.topology.placement.hosts a).boot ≠ (run.topology.placement.hosts b).boot) :
    let flow := run.full.protocol.events
    (Protocol.Native.completed (flow b) a.val).Perm (Protocol.Native.sent (flow a) b.val) :=
  (run.crossing a b remote).2.1

example {p : CheckedProgram} {n : Nat} (run : Host.Rejection p n) (r : Fin n) :
    World.trace .cold (Lifetime.observed (run.lifetime.events r)) = some .closed :=
  (run.topology.rejected.2 r).2.1

def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "expected a multi-host trace directory")
  let p ← IO.ofExcept (compile (← IO.FS.readFile "examples/multihost.llo"))
  let run ← Host.readRun p 3 directory
  let h := run.topology.placement
  let d := run.full.protocol.evidence.plan.transport
  let placement := d.placement.comp h.ranks
  let proc := run.full.protocol.events
  let life := run.full.lifetime.events
  let windows := run.full.windows.events
  let some dest := p.program.ops.findSome? (fun
    | .reduce site _ => some site
    | _ => none) | throw (IO.userError "missing reduction")
  for b in List.finRange h.boots.length do
    let rs : List (Fin 3) := h.ranks.fiber b
    let pids := (placement.fiber b).map d.index
    let values := rs.flatMap fun r => Protocol.Native.partials (proc r) dest
    let receipts := rs.flatMap (Window.Native.receipts windows)
    let contributions := (receipts.map fun recd => recd.keys.length * recd.count).sum
    IO.println s!"host {b.val} ranks {rs} PIDs {pids} partials {values} sum {CoTangent.pullbackCopy values}"
    IO.println s!"  contributions to owned words {contributions}"
    for r in rs do
      let some before := Lifetime.replay [] ((Lifetime.before (life r)).flatMap (Lifetime.changesOf (life r)))
        | throw (IO.userError "invalid resource history")
      let some after := Lifetime.replay [] (Lifetime.changes (life r))
        | throw (IO.userError "invalid cleanup")
      IO.println s!"  rank {r.val} before MPI_Finalize {repr (Lifetime.keys before)} after shutdown {repr (Lifetime.keys after)}"
  for a in List.finRange 3 do
    for b in List.finRange 3 do
      if h.host a == h.host b then continue
      let posted := Protocol.Native.sent (proc a) b.val
      let done := Protocol.Native.completed (proc b) a.val
      IO.println s!"rank {a.val} → {b.val} exchange sends {posted.length} completed {done.length}"
