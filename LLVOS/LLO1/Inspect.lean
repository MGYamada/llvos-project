module

public import LLVOS.LLO1.Package
import LLVOS.Targets

public section

namespace LLVOS.LLO1
open Lean System

def parameterInfo (p : Param) (extra : List (String × Json) := []) : Json :=
  Json.mkObj <| [("name", toJson (p.name.drop 1).toString),
    ("type", toJson (toString p.ty)), ("access", toJson p.access.name)] ++ extra

private def describe (kernel : Bool) (f : Function) : Json :=
  let parameters := f.params.mapIdx fun i p =>
    if !kernel then parameterInfo p else
    let read := f.readMode i
    parameterInfo p [("snapshot", toJson (read != .unused)), ("indexOnly", toJson (read == .index))]
  Json.mkObj [("name", .str f.name), ("parameters", .arr parameters),
    ("results", toJson (f.results.map toString)), ("blocks", toJson f.blocks.size)]

private def versions := [("generation", toJson ABI.generation), ("runtime", toJson ABI.runtime),
  ("image", toJson ABI.image), ("trace", toJson ABI.trace)]

def verifiedRank (p : Program) (size rank : Nat) (bindings : List String) :
    IO (String × Inputs) := do
  let (ir, inputs) ← IO.ofExcept (specialize p size rank bindings)
  IO.ofExcept ((← Reader.check ir.toUTF8).mapError toString)
  return (ir, inputs)

private def dumpIR (dir : FilePath) (logical rank : String) : IO Unit := do
  if ← dir.pathExists then throw <| IO.userError s!"dump directory already exists: {dir}"
  let tools ← Reader.tools
  IO.FS.createDir dir
  try
    IO.FS.writeFile (dir / "source.ll") logical
    IO.FS.writeFile (dir / "rank.ll") rank
    let result ← IO.Process.output {
      cmd := (tools.bin / "opt").toString, cwd := some dir
      args := #["-S", "-passes=verify,default<O2>,verify", "rank.ll", "-o", "rank-O2.ll"] }
    unless result.exitCode == 0 do throw <| IO.userError result.stderr
  catch e =>
    IO.FS.removeDirAll dir
    throw e

def inspectProgram (p : Program) (bindings : List String) (target : Option (Nat × Nat))
    (dump : Option FilePath) (json : Bool) : IO String := do
  let config := match p.count with
    | .size => "%size"
    | .fixed n => toString n
    | .argument i => p.entry.params[i]!.name
  let mut fields := versions ++ [("entry", describe false p.entry), ("system", .str config),
    ("kernels", .arr (p.kernels.map (describe true))), ("functions", .arr (p.functions.map (describe false)))]
  let mut lines := #[s!"LLO {ABI.generation}  Runtime {ABI.runtime}  Image {ABI.image}  Trace {ABI.trace}",
    s!"entry {p.entry.name} system {config}"]
  for f in p.kernels do lines := lines.push s!"kernel {f.name} ({f.blocks.size} blocks)"
  for f in p.functions do lines := lines.push s!"function {f.name} ({f.blocks.size} blocks)"
  if let some (size, rank) := target then
    let (ir, inputs) ← verifiedRank p size rank bindings
    if let some dir := dump then dumpIR dir (emit p) ir
    fields := fields ++ [("size", toJson size), ("rank", toJson rank),
      ("processes", toJson inputs.processes), ("symbol", .str ABI.entry)]
    lines := lines.push s!"rank {rank} of {size}, {inputs.processes} logical processes, @{ABI.entry}"
  else if !bindings.isEmpty then discard <| IO.ofExcept (p.bind 1 bindings)
  return if json then (Json.mkObj fields).compress else String.intercalate "\n" lines.toList

def emitObject (p : Program) (bindings : List String) (size rank : Nat)
    (src triple output : String) : IO Unit := do
  let format ← match triple with
    | "aarch64-unknown-linux-gnu" | "x86_64-unknown-linux-gnu" => pure "ELF"
    | "arm64-apple-macosx" => pure "Mach-O"
    | _ => throw <| IO.userError s!"unsupported object target {triple}"
  let (ir, inputs) ← verifiedRank p size rank bindings
  let target := if triple == "arm64-apple-macosx" then triple ++ "11.0.0" else triple
  let bytes ← Targets.codegen ir.toUTF8 #["-filetype=obj", "-relocation-model=pic", "-mtriple=" ++ target]
  Targets.save src output bytes [("target", .str target), ("format", .str format),
    ("entry", .str ABI.entry), ("arguments", toJson ["context", "results", "callbacks"]),
    ("callbacks", toJson ABI.callbacks), ("size", toJson size), ("rank", toJson rank),
    ("processes", toJson inputs.processes)] versions

end LLVOS.LLO1
