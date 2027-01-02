module

public import LLVOS.Reader
import LLVOS.ABI
import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Printer

/-! Local preflight checks for the dependencies of each deployment.
    Query the actual linked readers in subprocesses, so a missing shared
    library becomes a diagnostic instead of preventing the CLI from starting.
    No MPI initialization, test job or changes to the installation. -/

namespace LLVOS.Doctor
open Lean System
open Reader (llvmVersion)

private def reinstall := "Install the Runtime component from the same LLVOS build."
private def sdk := "Install the SDK component alongside Runtime with cmake --install."
private def llvmFix := s!"Use a complete LLVM {llvmVersion} installation. Reconfigure LLVOS if its location changed."
private def runtimeFix := s!"Check the MPI 5.0 and LLVM {llvmVersion} libraries available to llvos-run."

private structure Check where
  name : String
  path : String
  status : String
  detail : String
  fix : Option String := none
  deriving ToJson

private def check (name : String) (path : FilePath) (ok : Bool) (detail fix : String) : Check :=
  ⟨name, path.toString, if ok then "ok" else "error", detail, if ok then none else some fix⟩

private def file (path : FilePath) : IO Bool := do
  try
    let info ← path.metadata
    return info.type == .file && info.byteSize > 0
  catch _ => return false

private def commandPath (path : FilePath) : IO FilePath := do
  if path.parent.isSome then return path
  for dir in SearchPath.parse ((← IO.getEnv "PATH").getD "") do
    if ← file (dir / path) then return dir / path
  return path

private def probe (exe : FilePath) (args : Array String) : IO (List String) := do
  let r ← IO.Process.output { cmd := exe.toString, args }
  if r.exitCode != 0 then
    let reason := (r.stderr.trimAscii.take 512).toString
    throw <| IO.userError s!"exit {r.exitCode} {reason}"
  return (r.stdout.trimAscii.toString.splitOn "\n").map (·.trimAscii.toString)

-- Compare product families, never the MPI standard with a product version.
private def family (banner : String) : Option String :=
  if banner.startsWith "MPICH " || banner.startsWith "HYDRA build details:" then some "MPICH/Hydra"
  else if banner.startsWith "Open MPI " || banner.startsWith "Open MPI," ||
      ["mpiexec", "mpirun", "orterun"].any (fun cmd =>
        banner.startsWith (cmd ++ " (Open MPI)") || banner.startsWith (cmd ++ " (OpenRTE)")) then
    some "Open MPI"
  else none

private def linked (dir : FilePath) : IO (Array Check × Option String) := do
  let runner := dir / "llvos-run"
  try
    let [abi, llvm, llvmPath, mpi, mpiPath, library] ← probe runner #["--llvos-probe"]
      | throw <| IO.userError "incompatible runtime probe"
    let versions := s!"{ABI.generation} {ABI.runtime} {ABI.image} {ABI.trace}"
    return (#[
      check "LLO versions" runner (abi == versions) s!"Generation Runtime Image Trace = {abi}" reinstall,
      check "LLVM library" llvmPath (llvm == llvmVersion) llvm runtimeFix,
      check "MPI library" mpiPath (mpi == "5.0") s!"MPI {mpi}, {library}" runtimeFix], family library)
  catch e =>
    return (#[check "llvos-run" runner false e.toString (reinstall ++ " " ++ runtimeFix)], none)

private def executable (name : String) (path : FilePath) (fix : String)
    (verify : String → Bool := fun s => !s.isEmpty)
    (summary : List String → String := fun lines => lines.headD "") : IO Check := do
  let path ← commandPath path
  try
    let lines ← probe path #["--version"]
    let first := summary lines
    let detail := if first == "HYDRA build details:" then first ++ " " ++ (lines[1]?.getD "") else first
    return check name path (verify first) detail fix
  catch e => return check name path false e.toString fix

private def launcherCheck (launcher : FilePath) (library : Option String) : IO Check := do
  let result ← executable "mpiexec" launcher "Install the configured MPI launcher on the submit host."
  if result.status != "ok" then return result
  match library, family result.detail with
  | some lib, some exe =>
    if lib != exe then
      return check result.name result.path false s!"{exe} launcher does not match the {lib} library"
        s!"Reconfigure with -DMPIEXEC_EXECUTABLE=/path/to/mpiexec from the {lib} installation."
    return { result with detail := s!"{result.detail} (matches {lib} family)" }
  | _, _ => return { result with detail := s!"{result.detail} (available, MPI compatibility unverified)" }

-- Upstream prints a project banner before the version. Some packages
-- instead prefix the version line with the distributor's name.
private def llvmTool (bin : FilePath) (name : String) : IO Check :=
  executable name (bin / name) llvmFix
    (fun line => match line.splitOn "LLVM version " with
      | [_, tail] => (tail.splitOn " ").head? == some llvmVersion
      | _ => false)
    (fun lines => (lines.find? (·.contains "LLVM version ")).getD (lines.headD ""))

private def llvmTools (bin : FilePath) (all : Bool) : IO (Array Check) := do
  let mut items := #[]
  for tool in (if all then ["llvm-as", "llvm-dis", "opt", "lli"] else ["llvm-as", "llvm-dis"]) do
    items := items.push (← llvmTool bin tool)
  return items

private def archive (path : FilePath) : IO Bool := do
  if !(← file path) then return false
  try
    IO.FS.withFile path .read fun h => do
      return (← h.read 8) == "!<arch>\n".toUTF8
  catch _ => return false

private def linkChecks (config : FilePath) : IO (Array Check) := do
  try
    let compiler :: args ← Reader.linkArguments config | throw <| IO.userError "empty link configuration"
    let leanc := FilePath.mk compiler
    let lean := (leanc.parent.getD ".") / "lean"
    let fix := s!"Use the Lean {Lean.versionString} compiler and its matching leanc."
    let mut result := #[← executable "lean" lean fix (·.startsWith s!"Lean (version {Lean.versionString},"),
                        ← executable "leanc" leanc fix]
    for lib in ["libllo1_cpu.a", "libllvos_LLVOS.a"] do
      let some path := args.find? (fun a => (FilePath.mk a).fileName == some lib) | do
        result := result.push (check lib config false "absent from link configuration" sdk)
        continue
      let valid ← archive path
      result := result.push (check lib path valid (if valid then "found" else "missing or invalid archive") sdk)
    let mut libraries := 0
    for arg in args do
      unless arg.startsWith "/" do continue
      if (FilePath.mk arg).fileName.any (fun name => name.startsWith "libllvos_" || name == "libllo1_cpu.a") then continue
      libraries := libraries + 1
      unless ← file arg do
        result := result.push (check "link dependency" arg false "missing"
          "Restore the configured library or reconfigure LLVOS on this host.")
    result := result.push (check "link configuration" config (libraries > 0 && args.contains "-linitialize_minimal")
      s!"{libraries} external library paths" sdk)
    return result
  catch e => return #[check "link configuration" config false e.toString sdk]

private def toolChecks (config : FilePath) (profile : String) (mpi : Option String) : IO (Array Check) := do
  let root := config.parent.getD "."
  let bin := root / "bin"
  let driver := bin / "llvos-driver"
  let tool := bin / "llvos-import"
  let dev := profile == "sdk"
  let mut items := #[]
  let mut stock : Option FilePath := none
  try
    let [llvm, path] ← probe tool #["--llvos-probe"] | throw <| IO.userError "incompatible reader probe"
    stock := some path
    items := items.push (check "llvos-import" tool (llvm == llvmVersion) s!"LLVM {llvm}" reinstall)
  catch e =>
    items := items.push (check "llvos-import" tool false e.toString reinstall)
  let parent := root.parent.getD "."
  let publicBin := if root.fileName == some "llvos" && parent.fileName == some "lib" then
      (parent.parent.getD ".") / "bin"
    else bin
  for name in (if dev then ["llvos", "llvos-lli", "llvos-as", "llvos-dis", "llvos-opt", "llvos-link"] else ["llvos", "llvos-lli"]) do
    let path := publicBin / name
    let fix := if name == "llvos" || name == "llvos-lli" then reinstall else sdk
    try
      let resolved ← IO.FS.realPath path
      let expected ← IO.FS.realPath driver
      items := items.push (check name path (resolved == expected) resolved.toString fix)
    catch e => items := items.push (check name path false e.toString fix)
  let runner := publicBin / "llvos-image"
  items := items.push (check "llvos-image" runner (← file runner) "standalone runner" reinstall)
  if profile == "runtime" then return items
  if dev then
    if let some dir := stock then items := items ++ (← llvmTools dir true)
    let prefixDir := publicBin.parent.getD "."
    let installed := publicBin != bin
    let library := if installed then prefixDir / "lib" / "libllvos_check.a" else root / "libllvos_check.a"
    items := items.push (check "libllvos_check.a" library (← archive library) "checking API v1" sdk)
    let plugin := root / "LLVOSPass.so"
    items := items.push (check "LLVOSPass.so" plugin (← file plugin) s!"entry {ABI.entry}" sdk)
    if installed then
      for header in ["check.h", "check.hpp", "llo1.h", "LLO1ABI.h"] do
        let path := prefixDir / "include" / "llvos" / header
        items := items.push (check header path (← file path) "installed header" sdk)
    items := items.push (← executable "llvos-lsp" (publicBin / "llvos-lsp") sdk (· == "llvos-lsp 1"))
    let file := config.withExtension "llvm"
    try
      let _ :: _ :: launcher :: llvm :: _ := (← IO.FS.readFile file).splitOn "\n"
        | throw <| IO.userError "incomplete tool configuration"
      items := items.push (← launcherCheck launcher mpi)
      items := items.push (← executable "llvm-config" llvm llvmFix (· == llvmVersion))
    catch e => items := items.push (check "tool configuration" file false e.toString sdk)
    items := items ++ (← linkChecks config)
  try
    let tools ← Reader.tools
    if !dev || stock != some tools.bin then items := items ++ (← llvmTools tools.bin false)
    items := items.push (check "source reader" tools.bin true "configured tool directory" "")
    if dev then
      items := items.push (← llvmTool tools.bin "llc")
      items := items.push (← executable "C compiler" tools.cc "Install the configured host C compiler.")
  catch e =>
    let path := (← IO.getEnv "LLVM_CONFIG").getD (config.withExtension "llvm").toString
    items := items.push (check "source reader" path false e.toString
      s!"Set LLVM_CONFIG to llvm-config from LLVM {llvmVersion} or unset it to use the configured tools.")
  return items

public def usage := "llvos doctor [--profile sdk|runtime|source|application] [--json]"

public def report (args : List String) (version : String) : IO (String × Bool) := do
  if args == ["--help"] || args == ["-h"] then
    return (usage ++ "\n  sdk (default)   build, link and run programs\n" ++
      "  runtime         run checked Images and direct .llo programs\n" ++
      "  source          compile and check source on this node\n" ++
      "  application     check runtime libraries for applications from this build", true)
  let json := args.getLast? == some "--json"
  let profile ← match (if json then args.dropLast else args) with
    | [] => pure "sdk"
    | ["--profile", p] => pure p
    | _ => throw <| IO.userError usage
  unless ["sdk", "runtime", "source", "application"].contains profile do throw <| IO.userError usage
  let config ← Reader.linkConfig
  let (libraries, mpi) ← linked ((config.parent.getD ".") / "bin")
  let items ← if profile == "application" then pure libraries
    else do pure (libraries ++ (← toolChecks config profile mpi))
  let ok := items.all (·.status == "ok")
  let status := if ok then "ok" else "error"
  if json then
    let doc := Json.mkObj [("version", toJson 1), ("llvos", toJson version), ("profile", toJson profile),
      ("status", toJson status), ("checks", toJson items)]
    return (doc.compress, ok)
  let mut lines := #[s!"{version}  {profile}  {status}"]
  for item in items do
    lines := lines.push s!"  {item.status}  {item.name}  {item.path}  {item.detail}"
    if let some fix := item.fix then lines := lines.push s!"    {fix}"
  return (String.intercalate "\n" lines.toList, ok)

end LLVOS.Doctor
