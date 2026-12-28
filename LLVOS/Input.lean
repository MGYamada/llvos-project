module

public import LLVOS.Control.Verify
public import LLVOS.Control.Lower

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

/-- Every boot, including an implicit single block, passes the same SSA,
    resource and rank-protocol checks. Replay can request the original graph
    for ABI 8 captures made before single-block lowering. -/
def parseDistributed (text : String) (keepGraph := false) : IO (Except Diagnostics Input) := do
  let src ← Mixed.parse text
  return do
    let s ← src.mapError Diagnostic.single
    let p ← Control.Source.compile s
    if !keepGraph then
      if let some program := p.straightLine? then
        let checked ← program.check.mapError fun msg => (diagnostic .resourceState msg).single
        return .llo checked
    return .control p

/-- LLVM comments and quoted byte strings need not be UTF-8. Preserve the
    input verbatim through verification, code generation and IR output. -/
def checkHost (bytes : ByteArray) : IO (Except Diagnostics Input) := do
  match ← Reader.check bytes with
  | .ok () => return .ok (.llvm bytes)
  | .error d =>
    -- Keep the historical opening-line diagnostic for empty LLO worker
    -- bodies, but only after the standard LLVM reader has rejected them.
    if let some text := String.fromUTF8? bytes then
      if let .error err := Parser.parseWithReturn text then
        if err.reason.startsWith "missing 'ret " then return .error err.single
    return .error d.single

def parseBytes (bytes : ByteArray) (keepGraph := false) : IO (Except Diagnostics Input) := do
  if let some text := distributedSource bytes then return ← parseDistributed text keepGraph
  checkHost bytes

def parseInput (text : String) : IO (Except Diagnostics Input) := parseBytes text.toUTF8

def Input.configure (input : Input) (placement limit disabled : Option String) : Except String Input := do
  match input with
  | .llvm _ => return input
  | .llo p => return .llo (← p.configure placement limit disabled)
  | .control p =>
    let configured ← (← p.code.configure placement limit disabled).check
    return .control { configured with source := p.source }

end LLVOS
