import LLVOS.ABI

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected header output path"
  IO.FS.writeFile file LLVOS.ABI.header
