import LLVOS.LLO1.Inspect
import LLVOS.Doctor
import LLVOS.Targets
import LLVOS.Device.Plan

open LLVOS System

private def version := "LLVOS 0.1.4"

private def usage := version ++ "\n\n" ++
  "  llvos --version\n" ++
  "  llvos --help\n" ++
  "  " ++ Doctor.usage ++ "\n" ++
  "  llvos FILE.llo [-o OUTPUT]\n" ++
  "  llvos FILE.{ll,bc} [-o OUTPUT]  (ordinary LLVM host program)\n" ++
  "  llvos --check FILE|- [--json]\n" ++
  "  llvos --inspect FILE.llo [SIZE RANK [--jit-dump DIR]] [--json]\n" ++
  "  llvos --run-ref FILE.llo SIZE [--kernel-limit=N] [--dump-arrays]\n" ++
  "  llvos --emit-llo-ir FILE.llo\n" ++
  "  llvos --emit-llvm FILE.llo SIZE RANK\n" ++
  "  llvos --emit-object FILE.llo SIZE RANK --target TRIPLE -o OUTPUT\n" ++
  "  llvos --emit-image FILE.llo -o IMAGE\n" ++
  "  llvos --check-image IMAGE\n" ++
  "  llvos --embed-image IMAGE -o OUTPUT\n\n" ++
  "Distributed sources start with 'llo 1'. Choose one entry with --entry=NAME.\n" ++
  "Use --link-llvm=FILE.ll or --link-llvm=FILE.bc for each calculation library.\n" ++
  "Bind arguments with --llvos-arg=NAME=VALUE when checking or running a program.\n" ++
  "Run with mpiexec -n SIZE llvos-lli [--llvos-broadcast|--llvos-per-rank] FILE.llo\n" ++
  "or mpiexec -n SIZE llvos-image IMAGE. See llvos-lli --help for launch options.\n\n" ++
  "Offline device fixtures only (no LLO 1 execution)\n" ++
  "  llvos --emit-device-llvm FILE.llo\n" ++
  "  llvos --emit-device-plan FILE.llo SIZE RANK\n" ++
  "  llvos --check-device-trace FILE.llo SIZE RANK TRACE.json\n" ++
  "  llvos --emit-ptx FILE.llo -o OUTPUT\n" ++
  "  llvos --emit-tile FILE.llo -o OUTPUT"

private def number (s : String) : IO Nat :=
  IO.ofExcept (Parser.number s 2147483647)

private def readBytes (file : String) : IO ByteArray := do
  if file == "-" then (← IO.getStdin).readBinToEnd else IO.FS.readBinFile file

private def writeStdout (write : IO Unit) : IO Unit := do
  try
    write
    (← IO.getStdout).flush
  catch e =>
    throw (IO.userError s!"failed to write stdout: {e}")

private def printResult (value : String) : IO Unit := writeStdout (IO.println value)

open Lean in
private def report (status : String) (diagnostics : List Diagnostic)
    (unbound : Array LLO1.Param := #[]) : IO UInt32 := do
  let fields := [("version", toJson 1), ("status", toJson status), ("diagnostics", toJson diagnostics)]
  let fields := if unbound.isEmpty then fields else
    ("unbound", Json.arr (unbound.map (LLO1.parameterInfo ·))) :: fields
  printResult (Json.mkObj fields).compress
  return if status == "accepted" then 0 else 1

private def checkJson (args bindings : List String) (opts : LLO1.Options) : IO UInt32 := do
  let [file, "--json"] := args | return ← report "error" [diagnostic .usageError usage]
  if file == "--json" then return ← report "error" [diagnostic .usageError usage]
  let result ← try LLO1.readDocument file (← readBytes file) opts catch e =>
    return ← report "error" [diagnostic .inputError (toString e)]
  match result with
  | .error d => report "rejected" [d]
  | .ok doc =>
    if let .error d := doc.validate bindings then return ← report "rejected" [d]
    if let .source _ p := doc then
      if bindings.isEmpty then return ← report "accepted" [] p.entry.params
    report "accepted" []

private def document (file : String) (opts : LLO1.Options) : IO LLO1.Document := do
  IO.ofExcept ((← LLO1.readDocument file (← readBytes file) opts).mapError fun e => s!"{file}: {e}")

private def compile (file : String) (opts : LLO1.Options) : IO (LLO1.Image × LLO1.Program) := do
  IO.ofExcept ((← LLO1.compile file (← readBytes file) opts).mapError fun e => s!"{file}: {e}")

private def link (opts : LLO1.Options) (file output : String) : IO Unit := do
  if file.startsWith "-" then
    throw (IO.userError s!"unknown option or missing arguments for '{file}'\n{usage}")
  LLO1.distinctOutput (file :: opts.libraries.toList) output
  match ← document file opts with
  | .host ir => LLO1.stage output fun path => Reader.link ir path.toString
  | .source im _ => LLO1.linkImage im output

-- The offline device tools still operate on their original source fixtures.
-- A fixture is never passed to the CPU compiler, Image reader or MPI launcher.
private def device (file : String) (args : List String) : IO Execution := do
  unless file.endsWith ".llo" do throw <| IO.userError "expected an offline .llo device fixture"
  let input ← IO.ofExcept ((← parseDistributed (← IO.FS.readFile file)).mapError toString)
  let params := args.toArray.map ("--llvos-arg=" ++ ·)
  IO.ofExcept (input.prepare params (← IO.getEnv "LLVOS_PLACEMENT")
    (← IO.getEnv "LLVOS_HOST_LIMIT_BYTES") (← IO.getEnv "LLVOS_WINDOW_DISABLE"))

private def run (args bindings : List String) (opts : LLO1.Options) : IO Unit := do
  let command := args.headD ""
  if opts.explicit && command.startsWith "-" && !["--check", "--inspect", "--emit-llo-ir",
      "--emit-llvm", "--emit-image", "--emit-object", "--run-ref"].contains command then
    throw <| IO.userError "--entry and --link-llvm require an LLO 1 source command"
  if !bindings.isEmpty && (!command.startsWith "--" ||
      ["--help", "--version", "--emit-llo-ir", "--emit-image", "--embed-image"].contains command) then
    throw <| IO.userError "pass --llvos-arg when checking, specializing or running the program"
  let load := fun file => device file bindings
  match args with
  | ["--help"] | ["-h"] => printResult usage
  | ["--version"] => printResult version
  | ["--emit-llo-ir", file] =>
    let (_, p) ← compile file opts
    printResult (LLO1.emit p)
  | ["--emit-image", file, "-o", output] =>
    let (im, _) ← compile file opts
    LLO1.distinctOutput (file :: opts.libraries.toList) output
    LLO1.saveImage im output
  | ["--embed-image", file, "-o", output] =>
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
      | [file, n, r, "--jit-dump", dir] => pure (file, some (← number n, ← number r), some (FilePath.mk dir))
      | _ => throw (IO.userError usage)
    let (_, p) ← if file.endsWith ".image" && !opts.explicit then LLO1.readImage file else compile file opts
    printResult (← LLO1.inspectProgram p bindings rank dump json)
  | ["--check", file] =>
    let doc ← document file opts
    IO.ofExcept ((doc.validate bindings).mapError toString)
    printResult s!"{file}: OK"
  | ["--run-ref", file, n] =>
    let (_, p) ← compile file opts
    let out ← IO.ofExcept (LLO1.runReference p (← number n) bindings (opts.limit.getD ABI.defaultLimit))
    if opts.dumpArrays then
      for line in LLO1.formatArrays p out do printResult line
    if let some msg := out.error then throw <| IO.userError msg
    if !out.results.isEmpty then printResult (LLO1.formatResults p out.results)
  | ["--emit-llvm", file, n, rank] =>
    let doc ← document file opts
    let size ← number n
    let r ← number rank
    match doc with
    | .source _ p => printResult (← LLO1.verifiedRank p size r bindings).1
    | .host ir =>
      IO.ofExcept ((doc.validate bindings).mapError toString)
      writeStdout do (← IO.getStdout).write ir
  | ["--emit-object", file, n, rank, "--target", triple, "-o", output] =>
    let (_, p) ← compile file opts
    for path in [output, output ++ ".json"] do LLO1.distinctOutput (file :: opts.libraries.toList) path
    LLO1.emitObject p bindings (← number n) (← number rank) file triple output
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
    let bindings := parameters.map fun s => (s.drop "--llvos-arg=".length).toString
    let (opts, args) ← IO.ofExcept (LLO1.options args)
    if let "--check" :: rest := args then
      if rest.contains "--json" then return ← checkJson rest bindings opts
    run args bindings opts
    return 0
  catch e =>
    IO.eprintln s!"llvos: {e}"
    return 1
