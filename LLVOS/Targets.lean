module

public import LLVOS.Reader
import Lean.Data.Json.Printer

public section

namespace LLVOS.Targets
open Lean System

def codegen (input : ByteArray) (args : Array String) : IO ByteArray := do
  let t ← Reader.tools
  IO.FS.withTempDir fun dir => do
    IO.FS.writeBinFile (dir / "module.ll") input
    let verify ← IO.Process.output {
      cmd := (t.bin / "llvm-as").toString, cwd := some dir
      args := #["module.ll", "-o", "module.bc"] }
    unless verify.exitCode == 0 do throw <| IO.userError s!"invalid LLVM module: {verify.stderr}"
    let result ← IO.Process.output {
      cmd := (t.bin / "llc").toString, cwd := some dir
      args := args ++ #["module.bc", "-o", "artifact"] }
    unless result.exitCode == 0 do throw <| IO.userError s!"LLVM code generation failed: {result.stderr}"
    IO.FS.readBinFile (dir / "artifact")

/-- Emit a sidecar only after the backend has succeeded. Never silently
    replace an input module with either output. -/
def save (src output : String) (bytes : ByteArray) (metadata : List (String × Json))
    (versions : List (String × Json)) : IO Unit := do
  if output.isEmpty || output == "-" then throw <| IO.userError "specify a file for -o OUTPUT and its .json manifest"
  let manifest := output ++ ".json"
  let mut existing := #[]
  for file in [output, manifest] do
    match ← (FilePath.symlinkMetadata file).toBaseIO with
    | .error (.noFileOrDirectory ..) => pure ()
    | .error err => throw err
    | .ok info =>
      unless info.type == .file do throw <| IO.userError s!"output {file} must be a regular file"
      if src != "-" && (← IO.FS.realPath src) == (← IO.FS.realPath file) then
        throw <| IO.userError "refusing to overwrite the input program"
      existing := existing.push file
  let fields := [("version", toJson 1), ("llvm", toJson Reader.llvmVersion), ("bytes", toJson bytes.size)] ++ versions
  -- Stage both files next to their destinations. Replacing a directory
  -- entry by rename also preserves the source behind a hard link.
  let dir := ((FilePath.mk output).parent.getD ".") /
    s!".llvos-{← IO.Process.getPID}-{← IO.monoNanosNow}"
  let oldManifest := dir / "previous.json"
  let oldOutput := dir / "previous"
  let published ← IO.mkRef false
  IO.FS.createDir dir
  try
    IO.FS.writeBinFile (dir / "artifact") bytes
    IO.FS.writeFile (dir / "manifest") ((Json.mkObj (fields ++ metadata)).compress ++ "\n")
    -- Withdraw the old manifest first. Even an interruption between
    -- renames cannot leave it describing a newly published artifact.
    if existing.contains manifest then IO.FS.rename manifest oldManifest
    if existing.contains output then IO.FS.rename output oldOutput
    IO.FS.rename (dir / "artifact") output
    published.set true
    IO.FS.rename (dir / "manifest") manifest
  catch err =>
    try
      if (← published.get) && !existing.contains output then IO.FS.removeFile output
      if ← oldOutput.pathExists then IO.FS.rename oldOutput output
      if ← oldManifest.pathExists then IO.FS.rename oldManifest manifest
    catch restore =>
      throw <| IO.userError s!"{err}\nRestore failed: {restore}\nRecovery files retained in {dir}"
    IO.FS.removeDirAll dir
    throw err
  IO.FS.removeDirAll dir

end LLVOS.Targets
