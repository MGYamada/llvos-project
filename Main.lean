import LLVOS
import LLVOS.Doctor
import LLVOS.Inspect
import LLVOS.Targets
import LLVOS.Device.Plan

open LLVOS System

private def version := "LLVOS 0.1.4"

private def usage := version ++ "\n\n" ++
  "  llvos --version\n" ++
  "  llvos --help\n" ++
  "  llvos --emit-llo-ir FILE.llo [--entry=NAME] [--link-llvm=LIBRARY]...\n" ++
  "  llvos --emit-image FILE.llo -o IMAGE [--entry=NAME] [--link-llvm=LIBRARY]...\n" ++
  "  llvos --check-image IMAGE\n" ++
  "  llvos --embed-image IMAGE -o OUTPUT\n" ++
  "  " ++ Doctor.usage ++ "\n" ++
  "  llvos FILE.llo [-o OUTPUT]\n" ++
  "  llvos FILE.bc [-o OUTPUT] (LLVM or LLVOS bitcode, native build)\n" ++
  "  llvos FILE.ll [-o OUTPUT] (host executable, matching LLVM tools)\n" ++
  "  llvos --check FILE.llo|- [--llvos-arg=NAME=VALUE]... [--json]\n" ++
  "  llvos --inspect FILE [SIZE RANK [--jit-dump DIR]] [--llvos-arg=NAME=VALUE] [--json]\n" ++
  "  llvos --run-ref FILE.llo SIZE [--llvos-arg=NAME=VALUE]... [--kernel-limit=N] [--dump-arrays]\n" ++
  "  llvos --emit-protocol FILE.llo SIZE RANK\n" ++
  "  llvos --check-protocol-trace FILE.llo SIZE DIRECTORY\n" ++
  "  llvos --emit-windows FILE.llo SIZE RANK\n" ++
  "  llvos --check-window-trace FILE.llo SIZE DIRECTORY\n" ++
  "  llvos --check-traces FILE.llo SIZE DIRECTORY [--lifetime]\n" ++
  "  llvos --check-lifetime-trace FILE.llo SIZE DIRECTORY [--rejected]\n" ++
  "  llvos --check-multihost-traces FILE.llo SIZE DIRECTORY [--rejected]\n" ++
  "  llvos --emit-llvm FILE.llo SIZE RANK\n" ++
  "  llvos --emit-object FILE SIZE RANK --target TRIPLE -o OUTPUT\n" ++
  "  llvos --emit-device-llvm FILE\n" ++
  "  llvos --emit-device-plan FILE SIZE RANK\n" ++
  "  llvos --check-device-trace FILE SIZE RANK TRACE.json\n" ++
  "  llvos --emit-ptx FILE -o OUTPUT\n" ++
  "  llvos --emit-tile FILE -o OUTPUT\n\n" ++
  "Plain LLVM IR accepts either .ll or .llo. Run its @main directly.\n" ++
  "Native tools also accept distributed .bc for checking, replay and linking.\n" ++
  "Run with mpiexec -n SIZE llvos-lli [--llvos-broadcast|--llvos-per-rank] FILE.\n" ++
  "For define llo @boot(), use mpirun -np SIZE (MPI standard 5.0).\n" ++
  "For @boot(i64 %N), pass --llvos-arg=N=512 to execution, inspection and replay.\n" ++
  "For typed @boot parameters (i1..i64, f32, f64), repeat --llvos-arg=NAME=VALUE for each.\n" ++
  "Without a value --check verifies only the structure. Link before binding.\n" ++
  "Device plans, trace checks and code generation are offline only in v0.1.x.\n" ++
  "Use the same LLVOS_PLACEMENT, LLVOS_HOST_LIMIT_BYTES and LLVOS_WINDOW_DISABLE\n" ++
  "for launch, reference execution, inspection and replay.\n" ++
  "--run-ref computes logical results without checking arena budgets or transports.\n" ++
  "--emit-llvm assumes one shared-memory domain for host and route checks.\n" ++
  "MPI launch checks the actual placement, domains, limits and available routes."

private def number (s : String) : IO Nat :=
  IO.ofExcept (Parser.number s 2147483647)

private def readBytes (file : String) : IO ByteArray := do
  if file == "-" then (← IO.getStdin).readBinToEnd else IO.FS.readBinFile file

private def decodeInput (file : String) (bytes : ByteArray) (keepGraph := false) : IO Input := do
  let (input, _) ← IO.ofExcept ((← Toolchain.read bytes keepGraph).mapError
    (fun e => s!"{file}: {e}"))
  if let .control p := input then
    return .control { p with source := { p.source with file } }
  if let .template t source := input then return .template t { source with file }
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
private def report (status : String) (diagnostics : List Diagnostic)
    (unbound : Array Control.Parameter := #[]) : IO UInt32 := do
  let fields := [("version", toJson 1), ("status", toJson status), ("diagnostics", toJson diagnostics)]
  let fields := if unbound.isEmpty then fields else ("unbound", toJson unbound) :: fields
  printResult (Json.mkObj fields).compress
  return if status == "accepted" then 0 else 1

private def checkJson (args : List String) (params : Array String) (opts : LLO1.Options) : IO UInt32 := do
  let [file, "--json"] := args | return ← report "error" [diagnostic .usageError usage]
  if file == "--json" then return ← report "error" [diagnostic .usageError usage]
  let bytes ← try readBytes file catch e =>
    return ← report "error" [diagnostic .inputError (toString e)]
  if LLO1.isModule bytes || opts.entry.isSome || !opts.libraries.isEmpty then
    match ← LLO1.compile file bytes opts with
    | .error d => return ← report "rejected" [d]
    | .ok (_, p) =>
      if !params.isEmpty then
        if let .error e := p.bind 1 (params.toList.map fun s => (s.drop "--llvos-arg=".length).toString) then
          return ← report "rejected" [diagnostic .invalidArgument e]
      return ← report "accepted" []
  let parsed ← try Toolchain.read bytes catch e =>
    return ← report "error" [diagnostic .inputError (toString e)]
  match parsed with
  | .ok (input, _) =>
    if let .error d := input.checkArguments params then return ← report "rejected" [d]
    if let .template t _ := input then
      if params.isEmpty then return ← report "accepted" [] t.parameters
    report "accepted" []
  | .error ds => report "rejected" (ds.primary :: ds.others)

private def prepareInput (input : Input) (params : Array String) : IO Execution := do
  IO.ofExcept (input.prepare params (← IO.getEnv "LLVOS_PLACEMENT") (← IO.getEnv "LLVOS_HOST_LIMIT_BYTES")
    (← IO.getEnv "LLVOS_WINDOW_DISABLE"))

private def loadInput (file : String) (params : Array String) (keepGraph := false) : IO Execution := do
  prepareInput (← decodeInput file (← readBytes file) keepGraph) params

private def missingBoot : IO α :=
  throw <| IO.userError "distributed execution requires 'define llo @boot()' or an @boot with named integer parameters"

private def replay (params : Array String) (file size directory : String) (mode : LLVOS.Control.Replay.Mode) : IO Unit := do
  let n ← number size
  let result ← match ← loadInput file params (← mode.recordedGraph directory) with
    | .llvm .. => missingBoot
    | .control p invocation => LLVOS.Control.Replay.verify p n directory mode invocation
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

private def imageSource (image : String) (shared : Bool) (policy : Toolchain.Policy) : String := Id.run do
  -- Embed the canonical image as bytes, including any parameter name.
  let bytes := image.toUTF8.data.toList.map toString
  return "const char llvos_image[] = {" ++ String.intercalate "," bytes ++
    ",0};\n" ++ s!"const int llvos_shared = {if shared then 1 else 0};\n" ++
    s!"const int llvos_jit_o2 = {policy.code};\n"

private def link (opts : LLO1.Options) (src output : String) : IO Unit := do
  if src.startsWith "-" then
    throw (IO.userError s!"unknown option or missing arguments for '{src}'\n{usage}")
  if ← FilePath.pathExists output then
    if (← IO.FS.realPath src) == (← IO.FS.realPath output) then
      throw (IO.userError "refusing to overwrite the input program")
  let bytes ← IO.FS.readBinFile src
  if LLO1.isModule bytes || opts.entry.isSome || !opts.libraries.isEmpty then
    LLO1.distinctOutput (src :: opts.libraries.toList) output
    let (im, _) ← IO.ofExcept ((← LLO1.compile src bytes opts).mapError toString)
    return ← LLO1.linkImage im output
  let (input, policy) ← IO.ofExcept ((← Toolchain.read bytes (linking := true)).mapError
    (fun e => s!"{src}: {e}"))
  if let .llvm ir := input then return ← Reader.link ir output
  let some (image, shared) := input.image? | unreachable!
  let imageText := imageSource image shared policy
  let config ← Reader.linkConfig
  unless ← config.pathExists do
    throw (IO.userError "native runtime missing. Run cmake -S . -B build/native and cmake --build build/native")
  let args ← Reader.linkArguments config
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

private def run (args : List String) (params : Array String) (opts : LLO1.Options) : IO Unit := do
  let replay := replay params
  let load := fun file => loadInput file params
  let explicit := opts.entry.isSome || !opts.libraries.isEmpty
  if explicit && (args.headD "").startsWith "-" && !["--check", "--emit-llo-ir", "--emit-llvm", "--emit-image", "--run-ref"].contains (args.headD "") then
    throw <| IO.userError "--entry and --link-llvm require an LLO 1 source command"
  let compile := fun file bytes => do
    IO.ofExcept ((← LLO1.compile file bytes opts).mapError fun e => s!"{file}: {e}")
  let bindings := params.toList.map fun s => (s.drop "--llvos-arg=".length).toString
  if !params.isEmpty && !(args.headD "").startsWith "--" then
    throw <| IO.userError "link the unbound program and pass --llvos-arg to the executable"
  if !params.isEmpty && ["--help", "--version"].contains (args.headD "") then
    throw <| IO.userError "--llvos-arg requires a program"
  match args with
  | ["--help"] | ["-h"] => printResult usage
  | ["--version"] => printResult version
  | ["--emit-llo-ir", file] =>
    unless params.isEmpty do throw <| IO.userError "IR emission does not bind launch arguments"
    let (_, p) ← compile file (← readBytes file)
    printResult (LLO1.emit p)
  | ["--emit-image", file, "-o", output] =>
    unless params.isEmpty do throw <| IO.userError "Image creation does not bind launch arguments"
    let (im, _) ← compile file (← readBytes file)
    LLO1.distinctOutput (file :: opts.libraries.toList) output
    IO.FS.writeFile output im.encode
  | ["--embed-image", file, "-o", output] =>
    unless params.isEmpty do throw <| IO.userError "embedding does not bind launch arguments"
    LLO1.distinctOutput [file] output
    let (im, _) ← LLO1.readImage file
    LLO1.linkImage im output
  | ["--check-image", file] =>
    let (_, p) ← LLO1.readImage file
    unless bindings.isEmpty do discard <| IO.ofExcept (p.bind 1 bindings)
    printResult s!"{file}: OK"
  | "--inspect" :: rest =>
    let json := rest.getLast? == some "--json"
    let (file, rank, dump) ← match (if json then rest.dropLast else rest) with
      | [file] => pure (file, none, none)
      | [file, n, r] => pure (file, some (← number n, ← number r), none)
      | [file, n, r, "--jit-dump", dir] => pure (file, some (← number n, ← number r), some dir)
      | _ => throw (IO.userError usage)
    printResult (← Inspect.render file params rank dump json)
  | ["--check", file] =>
    let bytes ← readBytes file
    if explicit || LLO1.isModule bytes then
      let (_, p) ← compile file bytes
      unless bindings.isEmpty do discard <| IO.ofExcept (p.bind 1 bindings)
      return ← printResult s!"{file}: OK"
    let input ← decodeInput file bytes
    IO.ofExcept (input.checkArguments params)
    if let .template t _ := input then
      if params.isEmpty then
        let names := String.intercalate ", " (t.parameters.toList.map fun p => s!"{p.type} %{p.name}")
        return ← printResult s!"{file}: OK (structure only, unbound {names})"
    printResult s!"{file}: OK"
  | ["--run-ref", file, n] =>
    let size ← number n
    let bytes ← readBytes file
    if explicit || LLO1.isModule bytes then
      let (_, p) ← compile file bytes
      let out ← IO.ofExcept (LLO1.runReference p size bindings (opts.limit.getD ABI.defaultLimit))
      if opts.dumpArrays then
        for line in LLO1.formatArrays p out do printResult line
      if let some msg := out.error then throw <| IO.userError msg
      if !out.results.isEmpty then printResult (LLO1.formatResults p out.results)
      return
    let rows ← match ← prepareInput (← decodeInput file bytes) params with
      | .llo p => IO.ofExcept (Reference.run p size)
      | .control p _ => IO.ofExcept ((Control.Reference.run p size).map (·.out))
      | .llvm .. => missingBoot
    writeStdout do
      for row in rows do IO.println row
  | ["--emit-protocol", file, n, rank] =>
    let size ← number n
    let r ← number rank
    match ← load file with
    | .llo p => printResult (← IO.ofExcept (Protocol.inspect p size r))
    | .control p _ => printResult (← IO.ofExcept (Control.inspect p size r false))
    | .llvm .. => missingBoot
  | ["--check-protocol-trace", file, n, directory] =>
    replay file n directory .protocol
  | ["--emit-windows", file, n, rank] =>
    let size ← number n
    let r ← number rank
    match ← load file with
    | .llo p => printResult (← IO.ofExcept (Window.inspect p size r))
    | .control p _ => printResult (← IO.ofExcept (Control.inspect p size r true))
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
    let bytes ← readBytes file
    if explicit || LLO1.isModule bytes then
      let (_, p) ← compile file bytes
      let (ir, _) ← IO.ofExcept (LLO1.specialize p size r bindings)
      IO.ofExcept ((← Reader.check ir.toUTF8).mapError toString)
      return ← printResult ir
    let ir ← Targets.rankIR (← prepareInput (← decodeInput file bytes) params) size r
    writeStdout do (← IO.getStdout).write ir
  | ["--emit-object", file, n, rank, "--target", triple, "-o", output] =>
    Targets.emitObject (← load file) file (← number n) (← number rank) triple output
  | ["--emit-device-llvm", file] =>
    printResult (Device.nvptx (← Targets.kernels (← load file)))
  | ["--emit-device-plan", file, n, rank] =>
    let plan ← IO.ofExcept (Device.plan (← load file) (← number n) (← number rank))
    printResult (plan.description.pretty 100)
  | ["--check-device-trace", file, n, rank, trace] =>
    let plan ← IO.ofExcept (Device.plan (← load file) (← number n) (← number rank))
    let record ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile trace))
    IO.ofExcept (plan.check record)
    printResult "offline device trace accepted"
  | ["--emit-ptx", file, "-o", output] =>
    Targets.emitPTX (← Targets.kernels (← load file)) file output
  | ["--emit-tile", file, "-o", output] =>
    Targets.emitTile (← Targets.kernels (← load file)) file output
  | [file, "-o", output] => link opts file output
  | [file] => link opts file "a.out"
  | _ => throw (IO.userError usage)

def main (args : List String) : IO UInt32 := do
  try
    if let "doctor" :: rest := args then
      let (message, ok) ← Doctor.report rest version
      printResult message
      return if ok then 0 else 1
    let (parameters, args) := args.partition (fun arg => arg == "--llvos-arg" || arg.startsWith "--llvos-arg=")
    let (opts, args) ← IO.ofExcept (LLO1.options args)
    if let "--check" :: rest := args then
      if rest.contains "--json" then return ← checkJson rest parameters.toArray opts
    run args parameters.toArray opts
    return 0
  catch e =>
    IO.eprintln s!"llvos: {e}"
    return 1
