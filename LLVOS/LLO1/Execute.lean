module

public import LLVOS.LLO1.Emit
public import LLVOS.LLO1.Reference

public section

namespace LLVOS.LLO1

def checkedSource (bytes : ByteArray) (entry : Option String) (library : String) :
    Except Diagnostic (Image × Program) := do
  let some text := String.fromUTF8? bytes |
    throw <| diagnostic .syntaxError "expected UTF-8 LLO source"
  if text.contains '\x00' then throw <| diagnostic .syntaxError "embedded zero byte in source"
  let source ← parse text (if library.isEmpty then #[] else #[library]) entry
  return (source.image, ← check source)

/-- Direct MPI input shares the source checker with the offline compiler.
    The resulting Image is checked again on every rank before specialization. -/
@[export llvos_llo1_source]
def sourceImage (bytes : ByteArray) (entry library : String) : Except String String := do
  let choice := if entry.isEmpty then none else some entry
  let (image, _) ← (checkedSource bytes choice library).mapError toString
  return image.encode

def formatResults (p : Program) (results : Words) : String :=
  String.intercalate " " ((p.entry.results.zipWith format results).toList)

def formatArrays (p : Program) (out : Outcome) : Array String := Id.run do
  let mut lines := #[]
  for param in p.entry.params, xs in out.arrays do
    if param.access == .mut then
      let values := String.intercalate "," (xs.map (format param.ty)).toList
      lines := lines.push s!"{param.name.drop 1}=[{values}]"
  return lines

def specialize (p : Program) (size rank : Nat) (args : List String) :
    Except String (String × Inputs) := do
  let inputs ← p.inputs size args
  unless rank < size do throw "rank outside MPI world"
  return (emit p (some ⟨inputs.processes, rank, size, inputs.values⟩), inputs)

private def words (xs : Words) := String.intercalate " " (xs.map toString).toList

/-- Private in-process transfer to the CPU host. Every tag and the canonical
    bit pattern of every literal comes from the checked Lean representation. -/
private def layout (p : Program) (inputs : Inputs) : String := Id.run do
  let results := String.intercalate " " (p.entry.results.map (toString ∘ typeTag)).toList
  let mut text := s!"{p.entry.name} {inputs.processes} {p.entry.params.size} {p.entry.results.size} {results}\n"
  for param in p.entry.params, i in [:p.entry.params.size] do
    let desc := s!"{param.name.drop 1} {typeTag param.ty} {param.access.code} {inputs.values[i]!}"
    text := text ++ desc ++ match inputs.arrays[i]! with
      | some data => s!" 1 {words data}\n"
      | none => " 0\n"
  return text

/-- Decode and check afresh, including on ranks with no output. Never accept
    executable IR from an Image or from a launch argument. -/
@[export llvos_llo1_prepare]
def prepare (text : String) (size rank generation runtime : UInt32) (argv : String) :
    Except String (String × String × String) := do
  unless generation.toNat == ABI.generation && runtime.toNat == ABI.runtime do
    throw "incompatible LLO generation or Runtime version"
  let im ← Image.decode text
  let p ← (check {image := im}).mapError toString
  let args := if argv.isEmpty then [] else argv.splitOn "\n"
  let (ir, inputs) ← specialize p size.toNat rank.toNat args
  return (ir, layout p inputs, emit p)

@[export llvos_llo1_part]
def parsePart (tag : UInt32) (text : String) : Except String String := do
  let ty := if tag.toNat == ABI.floatTag then SSA.Ty.fp .f32
    else if tag.toNat == ABI.doubleTag then .fp .f64 else .int tag.toNat
  unless elementType ty do throw "invalid element type"
  return words (← listValues ty text)

end LLVOS.LLO1
