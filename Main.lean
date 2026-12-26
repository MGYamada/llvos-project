import LLVOS

open LLVOS System

private def version := "LLVOS 0.1.0"

private def usage := version ++ "\n\n" ++
  "  llvos --version\n" ++
  "  llvos --help\n" ++
  "  llvos FILE.llo [-o OUTPUT]\n" ++
  "  llvos --check FILE.llo\n" ++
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
  "for launch, reference execution, inspection and replay."

private def number (s : String) : IO Nat :=
  IO.ofExcept (Parser.number s 2147483647)

private def compileFile (file : String) : IO CheckedProgram := do
  let text ← IO.FS.readFile file
  IO.ofExcept ((compile text).mapError (fun e => s!"{file}: {e}"))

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
  | ["--help"] | ["-h"] => IO.println usage
  | ["--version"] => IO.println version
  | ["--check", file] =>
    let _ ← compileFile file
    IO.println s!"{file}: OK"
  | ["--run-ref", file, n] =>
    let p ← loadProgram file
    let rows ← IO.ofExcept (Reference.run p (← number n))
    for row in rows do IO.println row
  | ["--emit-protocol", file, n, rank] =>
    let p ← loadProgram file
    IO.println (← IO.ofExcept (Protocol.inspect p (← number n) (← number rank)))
  | ["--check-protocol-trace", file, n, directory] =>
    let p ← loadProgram file
    IO.println (← Protocol.Native.verifyDirectory p (← number n) directory)
  | ["--emit-windows", file, n, rank] =>
    let p ← loadProgram file
    IO.println (← IO.ofExcept (Window.inspect p (← number n) (← number rank)))
  | ["--check-window-trace", file, n, directory] =>
    let p ← loadProgram file
    IO.println (← Window.Native.verifyDirectory p (← number n) directory)
  | ["--check-traces", file, n, directory] =>
    let p ← loadProgram file
    IO.println (← CombinedTrace.verifyDirectory p (← number n) directory)
  | ["--check-traces", file, n, directory, "--lifetime"] =>
    let p ← loadProgram file
    IO.println (← CombinedTrace.verifyFullDirectory p (← number n) directory)
  | ["--check-lifetime-trace", file, n, directory] =>
    let p ← loadProgram file
    IO.println (← Lifetime.verifyDirectory p (← number n) directory)
  | ["--check-lifetime-trace", file, n, directory, "--rejected"] =>
    let p ← loadProgram file
    IO.println (← Lifetime.verifyDirectory p (← number n) directory .rejected)
  | ["--check-multihost-traces", file, n, directory] =>
    let p ← loadProgram file
    IO.println (← Host.verifyDirectory p (← number n) directory)
  | ["--check-multihost-traces", file, n, directory, "--rejected"] =>
    let p ← loadProgram file
    IO.println (← Host.verifyRejection p (← number n) directory)
  | ["--emit-llvm", file, n, rank] =>
    let p ← loadProgram file
    IO.print (← IO.ofExcept (emit p (← number n) (← number rank)))
  | [file, "-o", output] => link file output
  | [file] => link file "a.out"
  | _ => throw (IO.userError usage)

def main (args : List String) : IO UInt32 := do
  try
    run args
    return 0
  catch e =>
    IO.eprintln s!"llvos: {e}"
    return 1
