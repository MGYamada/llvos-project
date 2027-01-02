module

public import LLVOS.Input
public import LLVOS.Tile
public import LLVOS.Launcher

public section

namespace LLVOS.Targets
open Lean System

def rankIR (e : Execution) (size rank : Nat) : IO ByteArray := do
  match e with
  | .llvm original => pure original
  | .llo p => String.toUTF8 <$> IO.ofExcept (emit p size rank)
  | .control p _ => String.toUTF8 <$> IO.ofExcept (Control.emit p size rank)

def kernels (e : Execution) : IO (Array Device.Kernel) := do
  match e with
  | .llvm .. => throw <| IO.userError "device emission requires a checked @boot program"
  | .llo p => IO.ofExcept (Device.kernels p.program)
  | .control p _ => IO.ofExcept (Device.kernels p.program)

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
    (versions := [("adapter", toJson adapterVersion)]) : IO Unit := do
  if output.isEmpty || output == "-" then throw <| IO.userError "specify a file for -o OUTPUT and its .json manifest"
  let manifest := output ++ ".json"
  for file in [output, manifest] do
    match ← (FilePath.symlinkMetadata file).toBaseIO with
    | .error (.noFileOrDirectory ..) => pure ()
    | .error err => throw err
    | .ok info =>
      unless info.type == .file do throw <| IO.userError s!"output {file} must be a regular file"
      if src != "-" && (← IO.FS.realPath src) == (← IO.FS.realPath file) then
        throw <| IO.userError "refusing to overwrite the input program"
  let fields := [("version", toJson 1), ("llvm", toJson "23.1.7"), ("bytes", toJson bytes.size)] ++ versions
  -- Stage both files next to their destinations. Replacing a directory
  -- entry by rename also preserves the source behind a hard link.
  let dir := ((FilePath.mk output).parent.getD ".") /
    s!".llvos-{← IO.Process.getPID}-{← IO.monoNanosNow}"
  IO.FS.createDir dir
  try
    IO.FS.writeBinFile (dir / "artifact") bytes
    IO.FS.writeFile (dir / "manifest") ((Json.mkObj (fields ++ metadata)).compress ++ "\n")
    IO.FS.rename (dir / "artifact") output
    IO.FS.rename (dir / "manifest") manifest
  finally
    IO.FS.removeDirAll dir

def emitObject (e : Execution) (src : String) (size rank : Nat) (triple output : String) : IO Unit := do
  let format ← match triple with
    | "aarch64-unknown-linux-gnu" | "x86_64-unknown-linux-gnu" => pure "ELF"
    | "arm64-apple-macosx" => pure "Mach-O"
    | _ => throw <| IO.userError s!"unsupported object target {triple}"
  if e matches .llvm .. then throw <| IO.userError "rank object emission requires a checked @boot program"
  let ir ← rankIR e size rank
  let target := if triple == "arm64-apple-macosx" then triple ++ "11.0.0" else triple
  let bytes ← codegen ir #["-filetype=obj", "-relocation-model=pic", "-mtriple=" ++ target]
  let args := ["context", "spawn", "wait", "exchange", "reduce", "print", "release", "memory",
    "fieldAdd", "broadcast", "control"]
  save src output bytes [("target", .str target), ("format", .str format), ("entry", .str "llvos_entry"),
    ("arguments", toJson args), ("size", toJson size), ("rank", toJson rank),
    ("requires", .str "matching 64-bit LLVOS host callbacks and MPI 5.0")]

def emitPTX (ks : Array Device.Kernel) (src output : String) : IO Unit := do
  let ir := Device.nvptx ks
  let bytes ← codegen ir.toUTF8 #["-mtriple=nvptx64-nvidia-cuda", "-mcpu=sm_80", "-O=2"]
  save src output bytes [("target", .str "nvptx64-nvidia-cuda"), ("architecture", .str "sm_80"),
    ("format", .str "PTX"), ("kernels", toJson (ks.map (·.description))),
    ("threads", toJson Device.width), ("requires", .str "CUDA Driver API with PTX JIT")]

def emitTile (ks : Array Device.Kernel) (src output : String) : IO Unit := do
  let bytes ← IO.ofExcept (Tile.emit ks)
  save src output bytes [("target", .str "cuda-tile"), ("architecture", .str "sm_80"),
    ("format", .str "Tile IR"), ("bytecode", .str "13.2"),
    ("kernels", toJson (ks.map (·.description))), ("tileShape", toJson #[Device.width]),
    ("requires", .str "tileiras supporting CUDA Tile IR 13.2 and sm_80")]

end LLVOS.Targets
