import LLVOS

open LLVOS System

private def version := "LLVOS 0.1.1"

private def usage := version ++ "\n\n" ++
  "  llvos --version\n" ++
  "  llvos --help\n" ++
  "  llvos FILE.llo [-o OUTPUT]\n" ++
  "  llvos --check FILE.llo [--json]\n" ++
  "  llvos --run-ref FILE.llo SIZE\n" ++
  "  llvos --emit-protocol FILE.llo SIZE RANK\n" ++
  "  llvos --check-protocol-trace FILE.llo SIZE DIRECTORY\n" ++
  "  llvos --emit-windows FILE.llo SIZE RANK\n" ++
  "  llvos --check-window-trace FILE.llo SIZE DIRECTORY\n" ++
  "  llvos --check-traces FILE.llo SIZE DIRECTORY [--lifetime]\n" ++
  "  llvos --check-lifetime-trace FILE.llo SIZE DIRECTORY [--rejected]\n" ++
  "  llvos --check-multihost-traces FILE.llo SIZE DIRECTORY [--rejected]\n" ++
  "  llvos --emit-llvm FILE.llo SIZE RANK\n\n" ++
  "CPU target, MPI standard 5.0. Run the linked executable with mpirun -np SIZE.\n" ++
  "Use the same LLVOS_PLACEMENT, LLVOS_HOST_LIMIT_BYTES and LLVOS_WINDOW_DISABLE\n" ++
  "for launch, reference execution, inspection and replay.\n" ++
  "--run-ref computes logical results without checking arena budgets or transports.\n" ++
  "--emit-llvm assumes one shared-memory domain for host and route checks.\n" ++
  "MPI launch checks the actual placement, domains, limits and available routes."

private def number (s : String) : IO Nat :=
  IO.ofExcept (Parser.number s 2147483647)

private def compileFile (file : String) : IO CheckedProgram := do
  let text ← IO.FS.readFile file
  IO.ofExcept ((compile text).mapError (fun e => s!"{file}: {e}"))

-- A buffered write can succeed even when flushing the final row fails.
private def writeStdout (write : IO Unit) : IO Unit := do
  try
    write
    (← IO.getStdout).flush
  catch e =>
    throw (IO.userError s!"failed to write stdout: {e}")

private def printResult (value : String) : IO Unit :=
  writeStdout (IO.println value)

open Lean in
private def report (status : String) (diagnostics : List Diagnostic) : IO UInt32 := do
  printResult (Json.mkObj [("version", toJson 1), ("status", toJson status),
    ("diagnostics", toJson diagnostics)]).compress
  return if status == "accepted" then 0 else 1

private def checkJson (args : List String) : IO UInt32 := do
  let [file, "--json"] := args | return ← report "error" [diagnostic .usageError usage]
  if file == "--json" then return ← report "error" [diagnostic .usageError usage]
  let text ← try IO.FS.readFile file catch e =>
    return ← report "error" [diagnostic .inputError (toString e)]
  match compileDetailed text with
  | .ok _ => report "accepted" []
  | .error ds => report "rejected" (ds.primary :: ds.others)

private def loadProgram (file : String) : IO CheckedProgram := do
  let p ← compileFile file
  IO.ofExcept (p.configure (← IO.getEnv "LLVOS_PLACEMENT") (← IO.getEnv "LLVOS_HOST_LIMIT_BYTES")
    (← IO.getEnv "LLVOS_WINDOW_DISABLE"))

private def imageSource (p : CheckedProgram) : String := Id.run do
  let shared := p.program.usesShared
  -- Embed only compiler-allocated numeric registers and enumerated operations.
  let bytes := p.encode.toUTF8.data.toList.map toString
  return "const char llvos_image[] = {" ++ String.intercalate "," bytes ++
    ",0};\n" ++ s!"const int llvos_shared = {if shared then 1 else 0};\n"

private def linkConfig : IO FilePath := do
  if let some config ← IO.getEnv "LLVOS_LINK_CONFIG" then return config
  let bin := (← IO.appPath).parent.getD "."
  return bin / ".." / ".." / ".." / "build" / "native" / "llvos.link"

private def link (src output : String) : IO Unit := do
  if src.startsWith "-" then
    throw (IO.userError s!"unknown option or missing arguments for '{src}'\n{usage}")
  let p ← compileFile src
  let config ← linkConfig
  unless ← config.pathExists do
    throw (IO.userError "native runtime missing. Run cmake -S . -B build/native and cmake --build build/native")
  if ← FilePath.pathExists output then
    if (← IO.FS.realPath src) == (← IO.FS.realPath output) then
      throw (IO.userError "refusing to overwrite the input program")
  let args := ((← IO.FS.readFile config).splitOn "\n").filter (· != "")
  let compiler :: flags := args | throw (IO.userError s!"empty link configuration {config}")
  IO.FS.withTempDir fun dir => do
    let image := dir / "image.c"
    IO.FS.writeFile image (imageSource p)
    let result ← IO.Process.output {
      cmd := compiler
      args := #[image.toString] ++ flags.toArray ++ #["-o", output]
    }
    if !result.stderr.isEmpty then IO.eprint result.stderr
    if result.exitCode != 0 then throw (IO.userError s!"link failed (exit {result.exitCode})")

private def run (args : List String) : IO Unit := do
  match args with
  | ["--help"] | ["-h"] => printResult usage
  | ["--version"] => printResult version
  | ["--check", file] =>
    let _ ← compileFile file
    printResult s!"{file}: OK"
  | ["--run-ref", file, n] =>
    let p ← loadProgram file
    let rows ← IO.ofExcept (Reference.run p (← number n))
    writeStdout do
      for row in rows do IO.println row
  | ["--emit-protocol", file, n, rank] =>
    let p ← loadProgram file
    printResult (← IO.ofExcept (Protocol.inspect p (← number n) (← number rank)))
  | ["--check-protocol-trace", file, n, directory] =>
    let p ← loadProgram file
    printResult (← Protocol.Native.verifyDirectory p (← number n) directory)
  | ["--emit-windows", file, n, rank] =>
    let p ← loadProgram file
    printResult (← IO.ofExcept (Window.inspect p (← number n) (← number rank)))
  | ["--check-window-trace", file, n, directory] =>
    let p ← loadProgram file
    printResult (← Window.Native.verifyDirectory p (← number n) directory)
  | ["--check-traces", file, n, directory] =>
    let p ← loadProgram file
    printResult (← CombinedTrace.verifyDirectory p (← number n) directory)
  | ["--check-traces", file, n, directory, "--lifetime"] =>
    let p ← loadProgram file
    printResult (← CombinedTrace.verifyFullDirectory p (← number n) directory)
  | ["--check-lifetime-trace", file, n, directory] =>
    let p ← loadProgram file
    printResult (← Lifetime.verifyDirectory p (← number n) directory)
  | ["--check-lifetime-trace", file, n, directory, "--rejected"] =>
    let p ← loadProgram file
    printResult (← Lifetime.verifyDirectory p (← number n) directory .rejected)
  | ["--check-multihost-traces", file, n, directory] =>
    let p ← loadProgram file
    printResult (← Host.verifyDirectory p (← number n) directory)
  | ["--check-multihost-traces", file, n, directory, "--rejected"] =>
    let p ← loadProgram file
    printResult (← Host.verifyRejection p (← number n) directory)
  | ["--emit-llvm", file, n, rank] =>
    let p ← loadProgram file
    let ir ← IO.ofExcept (emit p (← number n) (← number rank))
    writeStdout (IO.print ir)
  | [file, "-o", output] => link file output
  | [file] => link file "a.out"
  | _ => throw (IO.userError usage)

def main (args : List String) : IO UInt32 := do
  try
    if let "--check" :: rest := args then
      if rest.contains "--json" then return ← checkJson rest
    run args
    return 0
  catch e =>
    IO.eprintln s!"llvos: {e}"
    return 1
