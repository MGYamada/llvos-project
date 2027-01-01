module

public import LLVOS.Control.Verify
public import LLVOS.Control.Lower

public section

namespace LLVOS

inductive Input where
  | llvm (source : ByteArray)
  | llo (program : CheckedProgram)
  | control (program : Control.Checked)
  | template (program : Control.Template) (source : Control.SourceMap)

/-- Dispatch once, irrespective of the suffix or operation. The host
    linker can then assemble its input directly into the object pipeline. -/
def distributedSource (bytes : ByteArray) : Option String :=
  (String.fromUTF8? bytes).filter Reader.markers

/-- Every source has one checked graph, including a zero-argument boot.
    Lowering to a linear execution plan happens only after binding. -/
def Mixed.Source.compile (s : Mixed.Source) : Except Diagnostics Input := do
  let (t, source) ← Control.Source.compileTemplate s
  return .template t source

def parseDistributed (text : String) : IO (Except Diagnostics Input) := do
  let src ← Mixed.parse text
  return (src.mapError Diagnostic.single).bind (·.compile)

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

def parseBytes (bytes : ByteArray) : IO (Except Diagnostics Input) := do
  if let some text := distributedSource bytes then return ← parseDistributed text
  checkHost bytes

def parseInput (text : String) : IO (Except Diagnostics Input) := parseBytes text.toUTF8

def Input.checkArguments (input : Input) (args : Array String) : Except Diagnostic Unit := do
  if args.isEmpty then return
  if let .template t _ := input then
    discard <| t.bind (← t.arguments args)
  else throw <| diagnostic .invalidArgument "unexpected --llvos-arg, this program has no @boot parameters"

/-- Execution paths cannot accidentally run a template without binding it. -/
inductive Execution where
  | llvm (source : ByteArray)
  | llo (program : CheckedProgram)
  | control (program : Control.Checked) (invocation : Option Control.Invocation)

def Input.prepare (input : Input) (args : Array String) (placement limit disabled : Option String) :
    Except String Execution := do
  unless input matches .template .. do (input.checkArguments args).mapError toString
  match input with
  | .llvm bytes => return .llvm bytes
  | .llo p => return .llo (← p.configure placement limit disabled)
  | .control p =>
    let configured ← (← p.code.configure placement limit disabled).check
    return .control { configured with source := p.source } none
  | .template t source =>
    let (invocation, p) ← Control.Invocation.prepare t args placement limit disabled
    if t.parameters.isEmpty then
      if let some program := p.straightLine? then return .llo (← program.check)
      return .control { p with source } none
    return .control { p with source } (some invocation)

def Input.configure (input : Input) (placement limit disabled : Option String) : Except String Input := do
  match ← input.prepare #[] placement limit disabled with
  | .llvm bytes => return .llvm bytes
  | .llo p => return .llo p
  | .control p _ => return .control p

end LLVOS
