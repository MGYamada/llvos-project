module

public import LLVOS.Parser

public section

/-! Dispatch on LLO syntax, independently of the filename. Keep pure LLVM
    modules intact. In particular no synthesized entry, target triple, data
    layout, or MPI dependencies belong on that path. -/

namespace LLVOS.Reader
open System

def linkConfig : IO FilePath := do
  if let some config ← IO.getEnv "LLVOS_LINK_CONFIG" then return config
  let bin := (← IO.appPath).parent.getD "."
  let sibling := bin / ".." / "llvos.link"
  if ← (sibling.withExtension "llvm").pathExists then return sibling
  return bin / ".." / ".." / ".." / "build" / "native" / "llvos.link"

/-- Only installed LLVOS archives use this prefix. Preserve external
    library paths and individual flags verbatim, including spaces. -/
def linkArguments (config : FilePath) : IO (List String) := do
  let args := ((← IO.FS.readFile config).splitOn "\n").filter (· != "")
  return args.map fun arg =>
    if arg.startsWith "@llvos/" then
      ((config.parent.getD ".") / (arg.drop 7).toString).toString
    else arg

/-- Only unquoted tokens can introduce LLO. LLVM strings (including quoted
    identifiers) can span lines. An escaped quote is written as a hex byte. -/
private def unquoted (line : String) (inside : Bool) : String × Bool := Id.run do
  let mut quoted := inside
  let mut out := ""
  for c in line.toList do
    if c == '"' then
      quoted := !quoted
      out := out.push '#'
    else if !quoted then
      if c == ';' then break
      out := out.push c
  return (out, quoted)

def visible (text : String) : String := Id.run do
  if !text.contains '"' then return text
  let mut lines := #[]
  let mut quoted := false
  for line in text.splitOn "\n" do
    let (body, inside) := unquoted line quoted
    quoted := inside
    lines := lines.push body
  return String.intercalate "\n" lines.toList

def markers (text : String) : Bool := Id.run do
  let mut quoted := false
  for line in text.splitOn "\n" do
    let (start, inside) := unquoted line quoted
    quoted := inside
    match (start.splitToList Char.isWhitespace).filter (· != "") with
    | "system" :: _ | "protocol" :: _ | "define" :: "llo" :: _ => return true
    | _ => pure ()
  return false

structure Tools where
  bin : FilePath
  cc : String

def tools (nativeBin : Option FilePath := none) : IO Tools := do
  let cc := (← IO.getEnv "CC").getD "cc"
  let override ← IO.getEnv "LLVM_CONFIG"
  if override.isNone then
    -- Standalone llvos-lli + llvos-run deployments have no SDK. Their
    -- parent directory need not be related to the tools at all.
    if let some bin := nativeBin then
      if (← IO.getEnv "LLVOS_LINK_CONFIG").isNone then return ⟨bin, cc⟩
    let config := (← linkConfig).withExtension "llvm"
    if ← config.pathExists then
      if let bin :: compiler :: _ := (← IO.FS.readFile config).splitOn "\n" then
        return ⟨bin, compiler⟩
  let candidates := override.map (fun x => [x]) |>.getD
    ["llvm-config-23", "llvm-config", "/opt/homebrew/opt/llvm/bin/llvm-config"]
  for cmd in candidates do
    try
      let result ← IO.Process.output { cmd, args := #["--version", "--bindir"] }
      if result.exitCode == 0 then
        if let "23.1.7" :: bin :: _ := result.stdout.splitOn "\n" then
          return ⟨bin, cc⟩
    catch _ => pure ()
  throw <| IO.userError "LLVM 23.1.7 tools missing. Set LLVM_CONFIG to the matching llvm-config"

private def invoke (exe : FilePath) (args : Array String) (cwd : Option FilePath := none) :
    IO IO.Process.Output := do
  unless ← exe.pathExists do
    throw <| IO.userError s!"missing LLVM tool {exe}. Check LLVM_CONFIG"
  IO.Process.output { cmd := exe.toString, args, cwd }

/-- The assembler verifies SSA, metadata, types and all LLVM instructions.
    Use a private file so '-' and leading dashes in user paths are literal. -/
private def assemble (t : Tools) (bytes : ByteArray) (dir : FilePath) (save : Bool) :
    IO (Except Diagnostic FilePath) := do
  let input := dir / "input.ll"
  let bc := dir / "input.bc"
  IO.FS.writeBinFile input bytes
  let flags := if save then #["-o", bc.toString] else #["--disable-output"]
  let r ← invoke (t.bin / "llvm-as") (#[input.toString] ++ flags)
  if r.exitCode == 0 then return .ok bc
  let parts := r.stderr.splitOn (input.toString ++ ":")
  let line := parts[1]?.bind fun s => ((s.splitOn ":").head?).bind decimalNat?
  let reason := (r.stderr.replace input.toString "<input>").trimAscii.toString
  return .error { diagnostic .syntaxError reason with line }

def check (bytes : ByteArray) : IO (Except Diagnostic Unit) := do
  let t ← tools
  IO.FS.withTempDir fun dir => do
    return (← assemble t bytes dir false).map (fun _ => ())

def disassemble (bytes : ByteArray) : IO (Except Diagnostic ByteArray) := do
  let t ← tools
  IO.FS.withTempDir fun dir => do
    let bc := dir / "input.bc"
    let ir := dir / "output.ll"
    IO.FS.writeBinFile bc bytes
    -- llvm-dis copies its input name into the ModuleID comment.
    let r ← invoke (t.bin / "llvm-dis") #["input.bc", "-o", "output.ll"] (some dir)
    if r.exitCode != 0 then
      return .error <| diagnostic .syntaxError (r.stderr.replace "input.bc" "<input>").trimAscii.toString
    return .ok (← IO.FS.readBinFile ir)

/-- Resolve LLVM identifiers and attributes with LLVM's own reader while
    keeping the original bytes available to the caller. -/
def canonicalBytes (bytes : ByteArray) (fallback : Option Diagnostic := none)
    (nativeBin : Option FilePath := none) : IO (Except Diagnostic String) := do
  let t ← try tools nativeBin catch e =>
    if let some d := fallback then return .error d
    throw e
  IO.FS.withTempDir fun dir => do
    match ← assemble t bytes dir true with
    | .error d => return .error ((fallback.filter (·.line == d.line)).getD d)
    | .ok bc =>
      let r ← invoke (t.bin / "llvm-dis") #[bc.toString, "-o", "-"]
      if r.exitCode != 0 then throw <| IO.userError r.stderr
      return .ok r.stdout

def canonical (text : String) (fallback : Option Diagnostic := none)
    (nativeBin : Option FilePath := none) : IO (Except Diagnostic String) :=
  canonicalBytes text.toUTF8 fallback nativeBin

def link (bytes : ByteArray) (output : String) : IO Unit := do
  let t ← tools
  IO.FS.withTempDir fun dir => do
    let bc ← IO.ofExcept (← assemble t bytes dir true)
    let obj := dir / "module.o"
    let r ← invoke (t.bin / "llc") #["-filetype=obj", "-relocation-model=pic",
      bc.toString, "-o", obj.toString]
    if r.exitCode != 0 then throw <| IO.userError s!"LLVM code generation failed: {r.stderr}"
    let result ← IO.Process.output { cmd := t.cc, args := #[obj.toString, "-o", output] }
    if result.exitCode != 0 then
      throw <| IO.userError s!"host link failed (check @main, target and dependencies): {result.stderr}"
    if !result.stderr.isEmpty then IO.eprint result.stderr

end LLVOS.Reader
