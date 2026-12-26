import LLVOS

open LLVOS Protocol.Native

/-! The two exchanges in examples/protocol.llo share tag 0. At two
    ranks, six sends from rank 1 to rank 0 match six receive requests.
    The second ticket is consumed first. -/

example {p : CheckedProgram} (run : Run p 2) :
    sendQueue (run.events 1) 0 = recvQueue (run.events 0) 1 :=
  run.evidence.aligned.fifo 1 0 (by decide)

example {p : CheckedProgram} (run : Run p 2) :
    (completed (run.events 0) 1).Perm (sent (run.events 1) 0) :=
  run.evidence.aligned.delivery 1 0

def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "expected a trace directory")
  let p ← IO.ofExcept (compile (← IO.FS.readFile "examples/protocol.llo"))
  let run ← readRun p 2 directory
  let received := completed (run.events 0) 1
  IO.println s!"posted tickets {(recvQueue (run.events 0) 1).map (·.ticket)}"
  IO.println s!"consumed tickets {received.map (·.header.message.ticket)}"
  IO.println s!"consumed values {received.map (·.value)}"
  for site in [4, 5] do
    let totals := (located run.events "root" site).map (·.2.2)
    IO.println s!"site {site} partials {partialValues run.events site} results {totals}"
