import LLVOS

open LLVOS System

private def version := "LLVOS 0.1.3"

private def usage := version ++ "\n\n" ++
  "  llvos --version\n" ++
  "  llvos --help\n" ++
  "  llvos FILE.llo [-o OUTPUT]\n" ++
  "  llvos FILE.bc [-o OUTPUT] (LLVM or LLVOS bitcode, native build)\n" ++
  "  llvos FILE.ll [-o OUTPUT] (host executable, matching LLVM tools)\n" ++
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
  "Plain LLVM IR accepts either .ll or .llo. Run its @main directly.\n" ++
  "Native tools also accept distributed .bc for checking, replay and linking.\n" ++
  "Run with mpiexec -n SIZE llvos-lli [--llvos-broadcast|--llvos-per-rank] FILE.\n" ++
  "For define llo @boot(), use mpirun -np SIZE (MPI standard 5.0).\n" ++
  "Use the same LLVOS_PLACEMENT, LLVOS_HOST_LIMIT_BYTES and LLVOS_WINDOW_DISABLE\n" ++
  "for launch, reference execution, inspection and replay.\n" ++
  "--run-ref computes logical results without checking arena budgets or transports.\n" ++
  "--emit-llvm assumes one shared-memory domain for host and route checks.\n" ++
  "MPI launch checks the actual placement, domains, limits and available routes."

private def number (s : String) : IO Nat :=
  IO.ofExcept (Parser.number s 2147483647)

private def readInput (file : String) (keepGraph := false) : IO Input := do
  let (input, _) ← IO.ofExcept ((← Toolchain.read (← IO.FS.readBinFile file) keepGraph).mapError
    (fun e => s!"{file}: {e}"))
  if let .control p := input then
    return .control { p with source := { p.source with file } }
  return input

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
  let bytes ← try IO.FS.readBinFile file catch e =>
    return ← report "error" [diagnostic .inputError (toString e)]
  let parsed ← try Toolchain.read bytes catch e =>
    return ← report "error" [diagnostic .inputError (toString e)]
  match parsed with
  | .ok _ => report "accepted" []
  | .error ds => report "rejected" (ds.primary :: ds.others)

private def loadInput (file : String) (keepGraph := false) : IO Input := do
  let input ← readInput file keepGraph
  if input matches .llvm .. then return input
  IO.ofExcept (input.configure (← IO.getEnv "LLVOS_PLACEMENT") (← IO.getEnv "LLVOS_HOST_LIMIT_BYTES")
    (← IO.getEnv "LLVOS_WINDOW_DISABLE"))

private def missingBoot : IO α :=
  throw <| IO.userError "distributed execution requires a 'define llo @boot()' entry"

private def replay (file size directory : String) (mode : LLVOS.Control.Replay.Mode) : IO Unit := do
  let n ← number size
  let result ← match ← loadInput file (← mode.recordedGraph directory) with
    | .llvm .. => missingBoot
    | .control p => LLVOS.Control.Replay.verify p n directory mode
    | .llo p =>
      match mode with
      | .protocol => Protocol.Native.verifyDirectory p n directory
      | .windows => Window.Native.verifyDirectory p n directory
      | .both => CombinedTrace.verifyDirectory p n directory
      | .full => CombinedTrace.verifyFullDirectory p n directory
      | .lifetime => Lifetime.verifyDirectory p n directory
      | .rejected => Lifetime.verifyDirectory p n directory .rejected
      | .hosts => Host.verifyDirectory p n directory
      | .hostsRejected => Host.verifyRejection p n directory
  printResult result

private def imageSource (image : String) (shared o2 : Bool) : String := Id.run do
  -- Embed only compiler-allocated numeric registers and enumerated operations.
  let bytes := image.toUTF8.data.toList.map toString
  return "const char llvos_image[] = {" ++ String.intercalate "," bytes ++
    ",0};\n" ++ s!"const int llvos_shared = {if shared then 1 else 0};\n" ++
    s!"const int llvos_jit_o2 = {if o2 then 1 else 0};\n"

private def link (src output : String) : IO Unit := do
  if src.startsWith "-" then
    throw (IO.userError s!"unknown option or missing arguments for '{src}'\n{usage}")
  if ← FilePath.pathExists output then
    if (← IO.FS.realPath src) == (← IO.FS.realPath output) then
      throw (IO.userError "refusing to overwrite the input program")
  let bytes ← IO.FS.readBinFile src
  let (input, o2) ← IO.ofExcept ((← Toolchain.read bytes (linking := true)).mapError
    (fun e => s!"{src}: {e}"))
  if let .llvm ir := input then return ← Reader.link ir output
  let some (image, shared) := input.image? | unreachable!
  let imageText := imageSource image shared o2
  let config ← Reader.linkConfig
  unless ← config.pathExists do
    throw (IO.userError "native runtime missing. Run cmake -S . -B build/native and cmake --build build/native")
  let args := ((← IO.FS.readFile config).splitOn "\n").filter (· != "")
  let compiler :: flags := args | throw (IO.userError s!"empty link configuration {config}")
  IO.FS.withTempDir fun dir => do
    let image := dir / "image.c"
    IO.FS.writeFile image imageText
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
    let _ ← readInput file
    printResult s!"{file}: OK"
  | ["--run-ref", file, n] =>
    let size ← number n
    let rows ← match ← loadInput file with
      | .llo p => IO.ofExcept (Reference.run p size)
      | .control p => IO.ofExcept ((Control.Reference.run p size).map (·.out))
      | .llvm .. => missingBoot
    writeStdout do
      for row in rows do IO.println row
  | ["--emit-protocol", file, n, rank] =>
    let size ← number n
    let r ← number rank
    match ← loadInput file with
    | .llo p => printResult (← IO.ofExcept (Protocol.inspect p size r))
    | .control p => printResult (← IO.ofExcept (Control.inspect p size r false))
    | .llvm .. => missingBoot
  | ["--check-protocol-trace", file, n, directory] =>
    replay file n directory .protocol
  | ["--emit-windows", file, n, rank] =>
    let size ← number n
    let r ← number rank
    match ← loadInput file with
    | .llo p => printResult (← IO.ofExcept (Window.inspect p size r))
    | .control p => printResult (← IO.ofExcept (Control.inspect p size r true))
    | .llvm .. => missingBoot
  | ["--check-window-trace", file, n, directory] =>
    replay file n directory .windows
  | ["--check-traces", file, n, directory] =>
    replay file n directory .both
  | ["--check-traces", file, n, directory, "--lifetime"] =>
    replay file n directory .full
  | ["--check-lifetime-trace", file, n, directory] =>
    replay file n directory .lifetime
  | ["--check-lifetime-trace", file, n, directory, "--rejected"] =>
    replay file n directory .rejected
  | ["--check-multihost-traces", file, n, directory] =>
    replay file n directory .hosts
  | ["--check-multihost-traces", file, n, directory, "--rejected"] =>
    replay file n directory .hostsRejected
  | ["--emit-llvm", file, n, rank] =>
    let size ← number n
    let r ← number rank
    let ir ← match ← loadInput file with
      | .llvm original => pure original
      | .llo p => String.toUTF8 <$> IO.ofExcept (emit p size r)
      | .control p => String.toUTF8 <$> IO.ofExcept (Control.emit p size r)
    writeStdout do (← IO.getStdout).write ir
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
