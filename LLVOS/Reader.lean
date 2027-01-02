module

public import LLVOS.FloatLiteral

public section

/-! LLVM tools for checking, reading and linking ordinary host modules. -/

namespace LLVOS.Reader
open System

-- CMake also reads this pin when checking the native LLVM toolchain.
def llvmVersion := "23.1.7"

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

structure Tools where
  bin : FilePath
  cc : String

def tools : IO Tools := do
  let cc := (← IO.getEnv "CC").getD "cc"
  let override ← IO.getEnv "LLVM_CONFIG"
  if override.isNone then
    let config := (← linkConfig).withExtension "llvm"
    if ← config.pathExists then
      if let bin :: compiler :: _ := (← IO.FS.readFile config).splitOn "\n" then
        return ⟨bin, compiler⟩
  let candidates := override.map (fun x => [x]) |>.getD
    ["llvm-config-" ++ (llvmVersion.splitOn ".").headD "", "llvm-config", "/opt/homebrew/opt/llvm/bin/llvm-config"]
  for cmd in candidates do
    try
      let result ← IO.Process.output { cmd, args := #["--version", "--bindir"] }
      if result.exitCode == 0 then
        if let version :: bin :: _ := result.stdout.splitOn "\n" then
          if version == llvmVersion then return ⟨bin, cc⟩
    catch _ => pure ()
  throw <| IO.userError s!"LLVM {llvmVersion} tools missing. Set LLVM_CONFIG to the matching llvm-config"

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
def canonicalBytes (bytes : ByteArray) : IO (Except Diagnostic String) := do
  let t ← tools
  IO.FS.withTempDir fun dir => do
    match ← assemble t bytes dir true with
    | .error d => return .error d
    | .ok bc =>
      let r ← invoke (t.bin / "llvm-dis") #[bc.toString, "-o", "-"]
      if r.exitCode != 0 then throw <| IO.userError r.stderr
      return .ok r.stdout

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
