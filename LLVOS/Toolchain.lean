module

public import LLVOS.Input
public import LLVOS.Launcher

public section

namespace LLVOS

/-- A file is independent of the future MPI world. Never accept a launch
    policy from disk, or silently lower a stored control graph on read. -/
private def Input.ofVersionedImage (image : String) : Except String (Input × Nat) := do
  if image.startsWith "{\"template\":" then
    let t ← Control.Template.decode image
    return (.template t {}, t.version)
  if image.startsWith "{\"control\":" then
    let (p, version) ← Control.Checked.decodeVersioned image
    if p.code.launch?.isSome then throw "launch options in stored control image"
    return (.control p, version)
  let (p, version) ← CheckedProgram.decodeVersioned image
  unless (if version == 8 then p.imageV8 else p.encode) == image do throw "noncanonical LLVOS image"
  if p.program.launch?.isSome then throw "launch options in stored program image"
  return (.llo p, version)

def Input.ofImage (image : String) : Except String Input :=
  (Input.ofVersionedImage image).map Prod.fst

def Input.image? : Input → Option (String × Bool)
  | .llo p => some (p.encode, p.program.usesShared)
  | .control p => some (p.code.encode, p.code.usesShared)
  | .template t _ => some (t.encode, t.usesShared)
  | .llvm _ => none

namespace Toolchain

/-- Advisory call names and source lines live outside the program image.
    A missing or unrecognized table never affects verification or execution. -/
abbrev CallNotes := Array (String × Nat)

/-- The byte codes match native/Policy.hpp. Embedded objects from earlier
    versions use the integers 0 (default) and 1 (O2). -/
structure Policy where
  name : String := "default"
  code : Nat := 0

private def policyOfTag (tag : String) : Except Diagnostics Policy := do
  match tag with
  | "0" => return {}
  | "2" => return ⟨"O2", 1⟩
  | "n" => return ⟨"O0", 'n'.toNat⟩
  | "1" => return ⟨"O1", '1'.toNat⟩
  | "3" => return ⟨"O3", '3'.toNat⟩
  | "s" => return ⟨"Os", 's'.toNat⟩
  | "z" => return ⟨"Oz", 'z'.toNat⟩
  | "i" => return ⟨"instcombine", 'i'.toNat⟩
  | "c" => return ⟨"simplifycfg", 'c'.toNat⟩
  | "p" => return ⟨"instcombine,simplifycfg", 'p'.toNat⟩
  | _ => throw (diagnostic .syntaxError "unknown JIT policy").single

structure Document where
  input : Input
  policy : Policy := {}
  format : String := "source"
  abi : Nat := CheckedProgram.imageVersion
  calls : CallNotes := #[]

private def sourceDocument (text : String) (keepGraph notes : Bool) (nativeBin : Option System.FilePath := none) :
    IO (Except Diagnostics Document) := do
  let src ← Mixed.parse text nativeBin
  return do
    let s ← src.mapError Diagnostic.single
    let input ← s.compile keepGraph
    let abi := match input with | .template t _ => t.version | _ => CheckedProgram.imageVersion
    let calls := if notes then (Mixed.calls s.source.boot).toArray else #[]
    return { input, abi, calls }

private def isBitcode (bytes : ByteArray) : Bool :=
  let signature := (bytes.extract 0 4).data
  signature == #[0x42, 0x43, 0xc0, 0xde] || signature == #[0xde, 0xc0, 0x17, 0x0b]

private def unpack (bytes : ByteArray) (notes : Bool) : IO (Except String String) := do
  let dir := (← Reader.linkConfig).parent.getD "."
  let command := dir / "bin" / "llvos-tool"
  unless ← command.pathExists do
    throw <| IO.userError "missing LLVOS bitcode reader. Run cmake -S . -B build/native and cmake --build build/native"
  let child ← do
    let (stdin, child) ← (← IO.Process.spawn {
      cmd := command.toString, args := #[if notes then "--unpack-with-calls" else "--unpack"]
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
def readDocument (bytes : ByteArray) (keepGraph := false) (linking := false) (notes := false) :
    IO (Except Diagnostics Document) := do
  let binary := isBitcode bytes
  let text := if binary then none else String.fromUTF8? bytes
  if let some src := text.filter Reader.markers then
    return ← sourceDocument src keepGraph notes
  -- LLVM comments may contain arbitrary bytes. Only the ASCII marker
  -- search may use replacement characters. Pass the original bytes on.
  let hasMarker := fun (s : String) =>
    s.contains "__DATA,__llvos" || (s.contains "__llvos_program" && s.contains "LLVOS|")
  if binary || hasMarker (match text with
      | some s => s
      | none => String.fromUTF8Lossy bytes) then
    match ← unpack bytes notes with
    | .error e => return .error (diagnostic .syntaxError e).single
    | .ok s =>
      if !s.isEmpty then
        return do
          -- Only the optional, single-line annotation comes before the
          -- delimiter. Always pass the entire original image to admission.
          let extra := if notes then (s.takeWhile (· != '\n')).toString else ""
          let payload := if notes then (s.dropWhile (· != '\n')).drop 1 else s.toSlice
          let image := (payload.drop 1).toString
          let (input, abi) ← (Input.ofVersionedImage image).mapError fun e =>
            (diagnostic .syntaxError s!"invalid LLVOS image: {e}. Reassemble the source").single
          let calls := if extra.isEmpty then #[] else
            ((Lean.Json.parse extra).bind (Lean.fromJson? (α := CallNotes))).toOption.getD #[]
          let format := if binary then "bitcode" else "ir"
          let policy ← policyOfTag (payload.take 1).toString
          return { input, policy, abi, calls, format }
  -- llvm-dis can print an invalid module. Check the recovered IR just like text.
  let ir ← if binary then
      match ← Reader.disassemble bytes with
      | .ok ir => pure ir
      | .error d => return .error d.single
    else pure bytes
  -- Reader.link already verifies the input while producing its object.
  if linking then return .ok { input := .llvm ir }
  return (← checkHost ir).map (fun input => { input })

def read (bytes : ByteArray) (keepGraph := false) (linking := false) :
    IO (Except Diagnostics (Input × Policy)) := do
  return (← readDocument bytes keepGraph linking).map fun d => (d.input, d.policy)

@[export llvos_is_source]
def isSource (bytes : ByteArray) : Bool :=
  (distributedSource bytes).isSome

@[export llvos_compile_document]
def compileDocument (text bin : String) (notes : Bool) : IO (Except String (String × String)) := do
  try
    let doc ← sourceDocument text false notes (if bin.isEmpty then none else some bin)
    return do
      let d ← doc.mapError toString
      let some (image, _) := d.input.image? | throw "missing @boot"
      return (image, if d.calls.isEmpty then "" else (Lean.toJson d.calls).compress)
  catch e =>
    return .error e.toString

@[export llvos_compile_source]
def compileSource (text : String) : IO (Except String String) := do
  return (← compileDocument text "" false).map Prod.fst

/-- Derive the shared-memory flag from the checked program on every rank. -/
@[export llvos_check_image]
def checkImage (image : String) : Except String Bool := do
  match ← Input.ofImage image with
  | .llo p => return p.program.usesShared
  | .control p => return p.code.usesShared
  | .template t _ => return t.usesShared
  | .llvm _ => throw "missing @boot"

end Toolchain
end LLVOS
