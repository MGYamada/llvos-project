import LLVOS

open LLVOS Window.Native

/-! Inspect examples/epochs.llo at three ranks. The fourth logical word of
    region zero is at rank 1, local offset 1. Step 13 closes the first
    additive epoch. Both observations below come from the captured run. -/

example {p : CheckedProgram} (run : Run p 3) :
    ((decode run.events).keysAt 0 13 (1, 1)).Perm
      ((receipts run.events 1).flatMap (Receipt.deliver 0 13 1)) :=
  run.evidence.verified.owner_receipts 1 0 13 1

def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "expected a trace directory")
  let p ← IO.ofExcept (compile (← IO.FS.readFile "examples/epochs.llo"))
  let run ← readRun p 3 directory
  let partials := (receipts run.events 1).filter (Receipt.includes 0 13 1)
  let keys := partials.flatMap Receipt.keys
  IO.println s!"{keys.length} keys {keys}"
  IO.println s!"incoming partials {partials.map Receipt.amount}"
  IO.println s!"owner increments {(decode run.events).deltasAt 0 13 (1, 1)}"
