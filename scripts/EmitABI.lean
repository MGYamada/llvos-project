import LLVOS.ABI

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected output header path"
  IO.FS.writeFile path LLVOS.ABI.header
