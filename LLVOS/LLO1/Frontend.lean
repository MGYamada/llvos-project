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

/-- LLVM checks each input before linking and the combined module afterwards.
    The same importer is linked into the direct MPI runner. -/
private def libraries (paths : Array String) : IO (Except Diagnostic String) := do
  if paths.isEmpty then return .ok ""
  let tool := ((← Reader.linkConfig).parent.getD ".") / "bin" / "llvos-import"
  unless ← tool.pathExists do
    return .error <| diagnostic .inputError "LLVM library importer missing. Build the native tools first."
  let r ← IO.Process.output {cmd := tool.toString, args := paths}
  if r.exitCode != 0 then return .error <| diagnostic .inputError r.stderr.trimAscii.toString
  return .ok r.stdout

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
  match (← libraries opts.libraries).bind (checkedSource bytes opts.entry) with
  | .error d => return .error d
  | .ok (im, program) =>
    let valid ← Reader.check (emit program).toUTF8
    return valid.map fun _ => (im, program)

def Options.explicit (opts : Options) : Bool := opts.entry.isSome || !opts.libraries.isEmpty

/-- Plain host modules go to stock LLVM. No distributed entry is discovered
    by unwrapping a host module or lowering an old source dialect. -/
inductive Document where
  | host (ir : ByteArray)
  | source (image : Image) (program : Program)

/-- Check canonical LLVM names, including quoted and escaped spellings.
    Disassembly removes source comments and resolves attribute groups.
    Preserve the caller's byte stream for ordinary host IR. -/
private def hostDocument (ir : ByteArray) (disassembled : Bool) : IO (Except Diagnostic Document) := do
  let raw := String.fromUTF8Lossy ir
  let checked ← if !disassembled && (raw.contains "llvos" || raw.contains '\\') then
      Reader.canonicalBytes ir
    else do pure ((← Reader.check ir).map fun _ => raw)
  return checked.bind fun canonical => do
    let visible := Reader.visible canonical
    let reservedAttr := (canonical.splitOn "\n").any fun line =>
      (line.startsWith "attributes #" || line.startsWith "declare " || line.startsWith "define ") &&
        line.contains " \"llvos."
    if reservedAttr || visible.contains "@llvos." || visible.contains "@llvos_entry_v" ||
        visible.contains "@llvos_embedded_v" || visible.contains "@__llvos_program" then
      throw <| diagnostic .inputError
        "generated or embedded distributed IR is not a source. Supply the original .llo file"
    return .host ir

def readDocument (file : String) (bytes : ByteArray) (opts : Options) :
    IO (Except Diagnostic Document) := do
  if opts.explicit || isModule bytes || (String.fromUTF8? bytes).any Reader.markers then
    return (← compile file bytes opts).map fun (im, p) => .source im p
  let magic := (bytes.extract 0 4).data
  let binary := magic == #[0x42, 0x43, 0xc0, 0xde] || magic == #[0xde, 0xc0, 0x17, 0x0b]
  let ir ← if binary then Reader.disassemble bytes else pure (.ok bytes)
  match ir with
  | .error d => return .error d
  | .ok ir => hostDocument ir binary

def Document.validate (doc : Document) (args : List String) : Except Diagnostic Unit := do
  if args.isEmpty then return
  match doc with
  | .host _ => throw <| diagnostic .invalidArgument "host LLVM modules do not accept --llvos-arg"
  | .source _ p =>
    discard <| (p.bind 1 args).mapError (diagnostic .invalidArgument ·)

end LLVOS.LLO1
