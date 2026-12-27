module

public import LLVOS.Control.Verify
public import LLVOS.Control.Protocol

public section

namespace LLVOS

inductive Input where
  | llvm (source : ByteArray)
  | llo (program : CheckedProgram)
  | control (program : Control.Checked)

/-- Dispatch once, irrespective of the suffix or operation. The host
    linker can then assemble its input directly into the object pipeline. -/
def distributedSource (bytes : ByteArray) : Option String :=
  (String.fromUTF8? bytes).filter Reader.markers

def parseDistributed (text : String) : IO (Except Diagnostics Input) := do
  let src ← Mixed.parse text
  return do
    let s ← src.mapError Diagnostic.single
    if !s.dynamic then return .llo (← s.linear)
    return .control (← Control.Source.compile s)

/-- LLVM comments and quoted byte strings need not be UTF-8. Preserve the
    input verbatim through verification, code generation and IR output. -/
def parseBytes (bytes : ByteArray) : IO (Except Diagnostics Input) := do
  if let some text := distributedSource bytes then return ← parseDistributed text
  match ← Reader.check bytes with
  | .ok () => return .ok (.llvm bytes)
  | .error d =>
    -- Keep the historical opening-line diagnostic for empty LLO worker
    -- bodies, but only after the standard LLVM reader has rejected them.
    if let some text := String.fromUTF8? bytes then
      if let .error ds := compileDetailed text then
        if ds.primary.reason.startsWith "missing 'ret " then return .error ds
    return .error d.single

def parseInput (text : String) : IO (Except Diagnostics Input) := parseBytes text.toUTF8

def Input.configure (input : Input) (placement limit disabled : Option String) : Except String Input := do
  match input with
  | .llvm _ => return input
  | .llo p => return .llo (← p.configure placement limit disabled)
  | .control p => return .control (← (← p.code.configure placement limit disabled).check)

end LLVOS
