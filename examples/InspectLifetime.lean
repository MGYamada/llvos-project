import LLVOS

open LLVOS Lifetime

/-! Replay examples/lifetime.llo with three physical ranks. These statements
    use the observations in the directory, including the actual call suffix. -/

example {p : CheckedProgram} (run : Run p 3 .success) (r : Fin 3) :
    World.trace .cold ((before (run.events r)).filterMap abstractEvent) = some (.draining 0) :=
  (run.evidence.quiescent r).1

example {p : CheckedProgram} (run : Run p 3 .success) (r : Fin 3) :
    replay [] ((before (run.events r)).flatMap (changesOf (run.events r))) = some [⟨.jit, []⟩] :=
  (run.evidence.quiescent r).2.1

example {p : CheckedProgram} (run : Run p 3 .success) (r : Fin 3) (k : Key) :
    ((changes (run.events r)).filterMap takeKey).count k =
    ((changes (run.events r)).filterMap giveKey).count k :=
  (run.evidence.safe r).balanced k

def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "expected a lifetime trace directory")
  let p ← IO.ofExcept (compile (← IO.FS.readFile "examples/lifetime.llo"))
  let run ← readRun p 3 directory
  for r in List.finRange 3 do
    let t := run.events r
    let some w := World.trace .cold ((before t).filterMap abstractEvent)
      | throw (IO.userError "invalid World")
    let some ledger := replay [] ((before t).flatMap (changesOf t))
      | throw (IO.userError "invalid resource state")
    let events := t.filter (·.kind == "retired")
    -- The first additive handle closed at step 16. The second remains open.
    let cut := t.toList.takeWhile (·.step != 17)
    let some pending := tickets [] cut | throw (IO.userError "invalid logical tickets")
    let some physical := replay [] (cut.flatMap (changesOf t))
      | throw (IO.userError "invalid additive close")
    let windows := (keys physical).filterMap fun k =>
      match k with | .window id => some id | _ => none
    IO.println s!"rank {r.val} readers of %x after each action {(samples t 0).map (·.readers)}"
    IO.println s!"rank {r.val} request completion steps {events.map (·.step)}"
    IO.println s!"rank {r.val} pending after step 16 {repr pending} with physical loans {windows}"
    IO.println s!"rank {r.val} before MPI_Finalize {repr w} {repr (keys ledger)}"
