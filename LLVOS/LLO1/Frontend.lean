module

public import LLVOS.LLO1.Execute
public import LLVOS.Reader

public section

namespace LLVOS.LLO1

def isModule (bytes : ByteArray) : Bool := Id.run do
  let some text := String.fromUTF8? bytes | return false
  for line in text.splitOn "\n" do
    let body := ((line.splitOn ";").headD "").trimAscii
    unless body.isEmpty do
      return (body.toString.splitToList Char.isWhitespace).head? == some "llo"
  return false

/-- Verify each auxiliary input with LLVM before importing the closed
    arithmetic subset. No embedded programs or distributed declarations. -/
private def library (path : String) : IO (Except Diagnostic String) := do
  let bytes ← IO.FS.readBinFile path
  let input ← if path.endsWith ".bc" then Reader.disassemble bytes
    else if path.endsWith ".ll" then pure (.ok bytes)
    else return .error <| diagnostic .inputError "expected a .ll or .bc calculation library"
  match input with
  | .error d => return .error d
  | .ok ir =>
    let some text := String.fromUTF8? ir |
      return .error <| diagnostic .inputError s!"invalid LLVM text in {path}"
    Reader.canonical text

structure Options where
  entry : Option String := none
  libraries : Array String := #[]
  limit : Option Nat := none
  dumpArrays : Bool := false

def options (args : List String) : Except String (Options × List String) := do
  let mut opts : Options := {}
  let mut rest := #[]
  for arg in args do
    if arg.startsWith "--entry=" then
      if opts.entry.isSome then throw "duplicate --entry"
      let name := (arg.drop "--entry=".length).toString
      opts := {opts with entry := some (if name.startsWith "@" then name else "@" ++ name)}
    else if arg.startsWith "--link-llvm=" then
      opts := {opts with libraries := opts.libraries.push (arg.drop "--link-llvm=".length).toString}
    else if arg.startsWith "--kernel-limit=" then
      if opts.limit.isSome then throw "duplicate --kernel-limit"
      let some n := decimalNat? (arg.drop "--kernel-limit=".length).toString |
        throw "invalid kernel execution limit"
      unless n > 0 && n < 2^63 do throw "invalid kernel execution limit"
      opts := {opts with limit := some n}
    else if arg == "--dump-arrays" then opts := {opts with dumpArrays := true}
    else rest := rest.push arg
  if (opts.limit.isSome || opts.dumpArrays) && rest[0]? != some "--run-ref" then
    throw "--kernel-limit and --dump-arrays require --run-ref or an Image runner"
  return (opts, rest.toList)

def compile (path : String) (bytes : ByteArray) (opts : Options) :
    IO (Except Diagnostic (Image × Program)) := do
  unless path == "-" || path.endsWith ".llo" do
    return .error <| diagnostic .inputError "a distributed source must be a .llo file"
  let some src := String.fromUTF8? bytes |
    return .error <| diagnostic .syntaxError "expected UTF-8 LLO source"
  let mut libs := #[]
  for path in opts.libraries do
    match ← library path with
    | .ok lib => libs := libs.push lib
    | .error d => return .error d
  match parse src libs opts.entry with
  | .error d => return .error d
  | .ok source =>
    match check source with
    | .error d => return .error d
    | .ok program =>
      let valid ← Reader.check (emit program).toUTF8
      return valid.map fun _ => (source.image, program)

end LLVOS.LLO1
