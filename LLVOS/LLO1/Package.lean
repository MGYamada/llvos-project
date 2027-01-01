module

public import LLVOS.LLO1.Frontend

public section

namespace LLVOS.LLO1
open System

def readImage (file : String) : IO (Image × Program) := do
  let bytes ← IO.FS.readBinFile file
  let some text := String.fromUTF8? bytes | throw <| IO.userError "invalid UTF-8 in Image"
  let image ← IO.ofExcept (Image.decode text)
  let p ← IO.ofExcept ((check {image}).mapError toString)
  IO.ofExcept ((← Reader.check (emit p).toUTF8).mapError toString)
  return (image, p)

def distinctOutput (inputs : List String) (output : String) : IO Unit := do
  if ← FilePath.pathExists output then
    let path ← IO.FS.realPath output
    for src in inputs do
      if src != "-" && (← IO.FS.realPath src) == path then
        throw <| IO.userError "refusing to overwrite an input"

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
  let config := (← Reader.linkConfig).withExtension "llo1"
  unless ← config.pathExists do throw <| IO.userError "LLO 1 SDK missing. Build the native tools first."
  let compiler :: flags ← Reader.linkArguments config |
    throw <| IO.userError s!"empty link configuration {config}"
  IO.FS.withTempDir fun dir => do
    let path := dir / "embedded.c"
    IO.FS.writeFile path (embedded im)
    let result ← IO.Process.output {
      cmd := compiler
      args := #[path.toString] ++ flags.toArray ++ #["-o", output]
    }
    if !result.stderr.isEmpty then IO.eprint result.stderr
    unless result.exitCode == 0 do throw <| IO.userError s!"LLO 1 link failed (exit {result.exitCode})"

end LLVOS.LLO1
