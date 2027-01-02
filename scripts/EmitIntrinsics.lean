import LLVOS.LLO1.Intrinsic

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected output path"
  let names := LLVOS.LLO1.Intrinsic.catalog.map fun (name, _) => reprStr ("llvm." ++ name)
  IO.FS.writeFile path ("// Generated from LLVOS/LLO1/Intrinsic.lean\n" ++
    String.intercalate ",\n" names ++ "\n")
