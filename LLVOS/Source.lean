module

public import LLVOS.Kernel.Parse

public section

namespace LLVOS.Parser

/-- Strip the declaration without shifting source locations. Validate the
    public spelling before lowering to the numeric worker and loan IR. -/
def sourceBody (text : String) : Except Diagnostic String := do
  let head :: rest := Parser.tokenize (Reader.visible text) |
    throw <| diagnostic .syntaxError "missing 'llo 1' declaration"
  if head.words.head? != some "llo" then
    throw <| SSA.Text.syntaxAt head "expected 'llo 1' on the first non-comment line"
  unless head.words == ["llo", toString ABI.generation] do
    throw <| SSA.Text.syntaxAt head "unsupported language generation, expected 'llo 1'"
  for l in rest do
    if l.words.head? == some "llo" then throw <| SSA.Text.syntaxAt l "duplicate 'llo 1' declaration"
    if l.words.contains "f32" || l.words.contains "f64" then
      throw <| SSA.Text.syntaxAt l "use float or double in LLO 1"
    if let _ :: "=" :: op :: _ := l.words then
      if ["eq", "ult", "sqrt", "window.sum", "window.max", "reduce.max"].contains op then
        throw <| SSA.Text.syntaxAt l s!"unsupported LLO 1 instruction '{op}'"
      if op == "launch" && l.words.getLast? != some ")" then
        throw <| SSA.Text.syntaxAt l "expected launch @kernel(%slice, ...)"
      if op.startsWith "reduce." && l.words.getLast? == some "all" then
        throw <| SSA.Text.syntaxAt l "expected %field, %scalar = reduce.OP TYPE %source on all"
    if let op :: ty :: _ := l.words.dropWhile (· != "=") |>.drop 1 then
      if op.startsWith "reduce." then
        let valid := if ty == "i64" then ["reduce.add", "reduce.umax"] else ["reduce.fadd", "reduce.maximum"]
        unless valid.contains op do
          throw <| (diagnostic .typeMismatch s!"unsupported reduction {op} {ty}").onLine l.number
  let lines := (text.splitOn "\n").toArray.set! (head.number-1) ""
  return String.intercalate "\n" lines.toList

/-- The straight-line ownership proof consumes the same public syntax. -/
def parse (text : String) : Except Diagnostic Source := do
  let (body, kernels, _) ← SliceKernel.extract (← sourceBody text)
  unless kernels.isEmpty do throw <| diagnostic .syntaxError "general kernels require graph admission"
  parseCore body

end LLVOS.Parser
