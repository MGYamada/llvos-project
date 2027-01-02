module

public import LLVOS.LLO1.Emit
public import LLVOS.LLO1.Reference

public section

namespace LLVOS.LLO1

private def explain (text : String) (d : Diagnostic) : Diagnostic := Id.run do
  let some n := d.line | return d
  let tokens := ((Parser.tokenize (((text.splitOn "\n")[n-1]?).getD "")).head?.map (·.words)).getD []
  let names := if d.names.isEmpty then (tokens.filter (·.startsWith "%")).eraseDups else d.names
  let hint := match d.code with
    | .unknownTicket => some "Use the ticket returned by launch"
    | .alreadyWaited => some "Wait exactly once on the live ticket on each path"
    | .loanConflict => some "Wait for the outstanding ticket before reusing the slice"
    | .unjoinedOperation => some "Wait for every launch before returning"
    | .unreleasedAllocation => some "Merge any pieces and release each private allocation before returning"
    | .unknownInstruction => some "Use a supported LLO 1 instruction"
    | _ => none
  return {d with names, suggestion := d.suggestion <|> hint}

def checkedSource (bytes : ByteArray) (entry : Option String) (library : String) :
    Except Diagnostic (Image × Program) := do
  let some text := String.fromUTF8? bytes |
    throw <| diagnostic .syntaxError "expected UTF-8 LLO source"
  if text.contains '\x00' then throw <| diagnostic .syntaxError "embedded zero byte in source"
  let source ← parse text (if library.isEmpty then #[] else #[library]) entry
  return (source.image, ← (check source).mapError (explain text))

/-- Direct MPI input shares the source checker with the offline compiler.
    The resulting Image is checked again on every rank before specialization. -/
@[export llvos_llo1_source]
def sourceImage (bytes : ByteArray) (entry library : String) : Except String (String × Array (Array Nat)) := do
  let choice := if entry.isEmpty then none else some entry
  let (image, p) ← (checkedSource bytes choice library).mapError toString
  let splits := p.entry.blocks.map fun b => (b.body.zip b.lines).filterMap fun (a, line) =>
    if a matches .split .. then some line else none
  return (image.encode, splits)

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
  text := text ++ s!"{p.kernels.size}\n"
  for k in p.kernels do text := text ++ k.name ++ "\n"
  return text

/-- Decode and check afresh, including on ranks with no output. Never accept
    executable IR from an Image or from a launch argument. -/
@[export llvos_llo1_prepare]
def prepare (bytes : ByteArray) (size rank generation runtime : UInt32) (argv : String) :
    Except String (String × String × String) := do
  unless generation.toNat == ABI.generation && runtime.toNat == ABI.runtime do
    throw "incompatible LLO generation or Runtime version"
  let im ← Image.decodeBytes bytes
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
