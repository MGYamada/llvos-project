module

public import LLVOS.Input
public import LLVOS.Launcher

public section

namespace LLVOS

/-- A file is independent of the future MPI world. Never accept a launch
    policy from disk, or silently lower a stored control graph on read. -/
def Input.ofImage (image : String) : Except String Input := do
  if image.startsWith "{\"control\":" then
    let p ← Control.Checked.decode image
    if p.code.launch?.isSome then throw "launch options in stored control image"
    return .control p
  let p ← CheckedProgram.decode image
  unless p.encode == image || p.imageV8 == image do throw "noncanonical LLVOS image"
  if p.program.launch?.isSome then throw "launch options in stored program image"
  return .llo p

def Input.image? : Input → Option (String × Bool)
  | .llo p => some (p.encode, p.program.usesShared)
  | .control p => some (p.code.encode, p.code.usesShared)
  | .llvm _ => none

namespace Toolchain

private def isBitcode (bytes : ByteArray) : Bool :=
  let signature := (bytes.extract 0 4).data
  signature == #[0x42, 0x43, 0xc0, 0xde] || signature == #[0xde, 0xc0, 0x17, 0x0b]

private def unpack (bytes : ByteArray) : IO (Except String String) := do
  let dir := (← Reader.linkConfig).parent.getD "."
  let command := dir / "bin" / "llvos-tool"
  unless ← command.pathExists do
    throw <| IO.userError "missing LLVOS bitcode reader. Run cmake -S . -B build/native and cmake --build build/native"
  let child ← do
    let (stdin, child) ← (← IO.Process.spawn {
      cmd := command.toString, args := #["--unpack"]
      stdin := .piped, stdout := .piped, stderr := .piped }).takeStdin
    stdin.write bytes
    stdin.flush
    pure child
  let stdout ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let stderr ← child.stderr.readToEnd
  let status ← child.wait
  let result ← IO.ofExcept stdout.get
  if status != 0 then return .error stderr.trimAscii.toString
  return .ok result

/-- Both file forms select the same checked input for the linker, reference
    interpreter and replay. Ordinary source still works without native tools. -/
def read (bytes : ByteArray) (keepGraph := false) (linking := false) :
    IO (Except Diagnostics (Input × Bool)) := do
  let binary := isBitcode bytes
  let text := if binary then none else String.fromUTF8? bytes
  if let some src := text.filter Reader.markers then
    return (← parseDistributed src keepGraph).map (·, false)
  -- LLVM comments may contain arbitrary bytes. Only the ASCII marker
  -- search may use replacement characters. Pass the original bytes on.
  let hasMarker := fun (s : String) =>
    s.contains "__DATA,__llvos" || (s.contains "__llvos_program" && s.contains "LLVOS|")
  if binary || hasMarker (match text with
      | some s => s
      | none => String.fromUTF8Lossy bytes) then
    match ← unpack bytes with
    | .error e => return .error (diagnostic .syntaxError e).single
    | .ok s =>
      if !s.isEmpty then
        return do
          let p ← (Input.ofImage (s.drop 1).toString).mapError fun e =>
            (diagnostic .syntaxError s!"invalid LLVOS image: {e}. Reassemble the source").single
          return (p, s.startsWith "2")
  -- llvm-dis can print an invalid module. Check the recovered IR just like text.
  let ir ← if binary then
      match ← Reader.disassemble bytes with
      | .ok ir => pure ir
      | .error d => return .error d.single
    else pure bytes
  -- Reader.link already verifies the input while producing its object.
  if linking then return .ok (.llvm ir, false)
  return (← checkHost ir).map (·, false)

@[export llvos_is_source]
def isSource (bytes : ByteArray) : Bool :=
  (distributedSource bytes).isSome

@[export llvos_compile_source]
def compileSource (text : String) : IO (Except String String) := do
  try
    let input ← parseDistributed text
    return do
      let some (image, _) := (← input.mapError toString).image? | throw "missing @boot"
      return image
  catch e =>
    return .error e.toString

/-- Derive the shared-memory flag from the checked program on every rank. -/
@[export llvos_check_image]
def checkImage (image : String) : Except String Bool := do
  match ← Input.ofImage image with
  | .llo p => return p.program.usesShared
  | .control p => return p.code.usesShared
  | .llvm _ => throw "missing @boot"

end Toolchain
end LLVOS
