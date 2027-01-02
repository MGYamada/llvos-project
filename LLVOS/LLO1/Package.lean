module

public import LLVOS.LLO1.Frontend

public section

namespace LLVOS.LLO1
open System

def readImage (file : String) : IO (Image × Program) := do
  let bytes ← IO.FS.readBinFile file
  let image ← IO.ofExcept (Image.decodeBytes bytes)
  let p ← IO.ofExcept ((check {image}).mapError toString)
  IO.ofExcept ((← Reader.check (emit p).toUTF8).mapError toString)
  return (image, p)

def distinctOutput (inputs : List String) (output : String) : IO Unit := do
  if ← FilePath.pathExists output then
    let path ← IO.FS.realPath output
    for src in inputs do
      if src != "-" && (← IO.FS.realPath src) == path then
        throw <| IO.userError "refusing to overwrite an input"

/-- Stage the complete output next to its destination. Renaming also keeps
    a source file intact when the destination was a hard link to it. -/
def stage (output : String) (produce : FilePath → IO Unit) : IO Unit := do
  if output.isEmpty || output == "-" then throw <| IO.userError "specify a file for -o"
  let parent := (FilePath.mk output).parent.getD "."
  let dir := parent / s!".llvos-{← IO.Process.getPID}-{← IO.monoNanosNow}"
  IO.FS.createDir dir
  try
    let tmp := dir / "output"
    produce tmp
    IO.FS.rename tmp output
  finally
    IO.FS.removeDirAll dir

def saveImage (im : Image) (output : String) : IO Unit :=
  stage output fun path => IO.FS.writeFile path im.encode

private def embedded (im : Image) : String := Id.run do
  let bytes := im.encode.toUTF8.data
  let mut lines := #[]
  for i in [:bytes.size:32] do
    lines := lines.push (String.intercalate "," ((bytes.extract i (i+32)).map toString).toList)
  return "#include <stddef.h>\n" ++
    s!"extern int {ABI.imageMain}(int, char **, const char *, size_t);\n" ++
    s!"const unsigned char {ABI.imageSymbol}[] = " ++ "{\n" ++
    String.intercalate ",\n" lines.toList ++ "\n};\n" ++
    "int main(int argc, char **argv) {\n" ++
    s!"  return {ABI.imageMain}(argc, argv, (const char *){ABI.imageSymbol}, sizeof({ABI.imageSymbol}));\n" ++
    "}\n"

/-- Link only an array of canonical Image bytes and a trampoline. The
    checked runtime has the sole implementation of distributed execution. -/
def linkImage (im : Image) (output : String) : IO Unit := do
  let config ← Reader.linkConfig
  unless ← config.pathExists do throw <| IO.userError "LLO 1 SDK missing. Build the native tools first."
  let compiler :: flags ← Reader.linkArguments config |
    throw <| IO.userError s!"empty link configuration {config}"
  stage output fun dest => IO.FS.withTempDir fun dir => do
    let path := dir / "embedded.c"
    IO.FS.writeFile path (embedded im)
    let result ← IO.Process.output {
      cmd := compiler
      args := #[path.toString] ++ flags.toArray ++ #["-o", dest.toString]
    }
    if !result.stderr.isEmpty then IO.eprint result.stderr
    unless result.exitCode == 0 do throw <| IO.userError s!"LLO 1 link failed (exit {result.exitCode})"

end LLVOS.LLO1
