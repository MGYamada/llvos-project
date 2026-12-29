module

public import LLVOS.Reader
public import LLVOS.Boot
public import LLVOS.SSA.Inline
public import LLVOS.Kernel.Parse

public section

namespace LLVOS.Mixed
open Parser (Line)

/-- Protocol declarations are not executable instructions. Boot retains
    all terminators, including the final ret, for control-flow validation. -/
structure Source where
  source : Parser.Source
  protocols : List Line := []
  parameters : Array Control.Parameter := #[]
  kernels : List (String × SliceKernel) := []

private def bootParameters (head : Line) : Except Diagnostic (Array Control.Parameter) := head.check do
  let bad := diagnostic .syntaxError "expected 'define llo @boot() {' or a comma-separated list of typed @boot parameters"
  let "(" :: rest := head.words.drop 3 | throw bad
  let "{" :: ")" :: rev := rest.reverse | throw bad
  if rev.isEmpty then return #[]
  let mut parameters := #[]
  let mut names : Std.HashSet String := {}
  for words in rev.reverse.splitOn "," do
    let [ty, arg] := words | throw bad
    Parser.parameterName arg
    if names.contains arg then throw <| diagnostic .duplicateName s!"duplicate @boot parameter {arg}" [arg]
    let p : Control.Parameter := { name := (arg.drop 1).toString, type := ty }
    p.check
    parameters := parameters.push p
    names := names.insert arg
  return parameters

/-- Worker names and original call lines in source block order. This
    information is optional once all calls have numeric worker IDs. -/
def calls (body : List Line) : List (String × Nat) :=
  body.filterMap fun l => match l.words with
    | _ :: "=" :: "spawn" :: fn :: _ | _ :: "=" :: "launch" :: fn :: _ => some (fn, l.number)
    | _ => none

/-- llvm-dis escapes embedded quotes and newlines as hex bytes. Keep the
    surrounding quotes so a label and its uses have the same spelling. -/
private def canonicalLines (ir : String) : Array Line := Id.run do
  let mut lines := #[]
  for (line, number) in (ir.splitOn "\n").zipIdx 1 do
    let mut words := #[]
    let mut word := ""
    let mut quoted := false
    let mut payload := false
    for c in line.toList do
      if c == '"' then
        quoted := !quoted
        word := word.push c
      else if quoted then word := word.push c
      else if payload then
        word := word.push c
        if c == ')' then payload := false
      else if c == '(' && ["+nan", "-nan", "+snan", "-snan"].contains word then
        -- A symbolic NaN and its payload form one operand.
        payload := true
        word := word.push c
      else if c == ';' then break
      else if c.isWhitespace || "(),={}[]".contains c then
        if !word.isEmpty then words := words.push word
        word := ""
        if !c.isWhitespace then words := words.push (String.singleton c)
      else word := word.push c
    if !word.isEmpty then words := words.push word
    if !words.isEmpty then lines := lines.push (Line.mk number words.toList)
  return lines

private def importUsed (base : Parser.Source) (ir : String) : Except Diagnostic Parser.Source := do
  let used := calls base.boot
  let mut m : SSA.Inline.Module := {}
  let mut header : Option Line := none
  let mut body := #[]
  for l in canonicalLines ir do
    if let some head := header then
      if l.words != ["}"] then
        body := body.push l
        continue
      header := none
      let some name := head.words.find? (·.startsWith "@") | continue
      if (base.workers.toList.drop 3).any (·.1 == name) then
        throw <| diagnostic .duplicateName s!"duplicate worker {name}" [name]
      m := { m with defs := m.defs.insert name ⟨head.words, body.toList⟩ }
    else if l.words.head? == some "define" then
      header := some l
      body := #[]
    else if let "attributes" :: id :: "=" :: attrs := l.words then
      m := { m with attrs := m.attrs.insert id attrs }
    else if l.words.head? == some "declare" then
      if let some name := l.words.find? (·.startsWith "@") then
        if let some site := used.lookup name then
          throw <| (diagnostic .unknownWorker s!"worker {name} has no definition").onLine site
    else if let name :: "=" :: _ := l.words then
      if let some site := used.lookup name then
        throw <| (diagnostic .unknownWorker s!"{name} is not a worker function").onLine site
  let mut workers := base.workers
  let mut seen : Std.HashSet String := {}
  for (name, site) in used do
    if seen.contains name || !m.defs.contains name then continue
    seen := seen.insert name
    let w ← (SSA.Inline.worker m name).mapError fun d =>
      { d with line := some site, reason := s!"cannot use {name} as a distributed worker: {d.reason}" }
    workers := (workers.filter (·.1 != name)).push (name, w)
  return { base with workers }

/-- Keep functions with LLO-only instructions in the original checker
    even when their neighbors use standard LLVM syntax. The legacy result
    of eq/ult is an i64. LLVM icmp produces an i1. -/
private def dialectLines (lines boot : List Line) : Std.HashSet Nat := Id.run do
  let paired := boot.filterMap fun l => match l.words with
    | _ :: "=" :: "launch" :: fn :: _ => if l.words.contains "," then some fn else none
    | _ => none
  let mut begin := none
  let mut dialect := false
  let mut result : Std.HashSet Nat := {}
  for l in lines do
    if l.words.head? == some "define" then
      begin := some l.number
      dialect := l.words[1]? == some "kernel" ||
        (l.words[2]?.any (paired.contains ·) && l.words.contains ",")
    let some fromLine := begin | continue
    if l.words.contains "f32" || l.words.contains "f64" ||
        (l.words[1]? == some "=" && l.words[2]?.any (["eq", "ult"].contains ·)) then dialect := true
    if l.words == ["}"] || l.words.getLast? == some "}" then
      if dialect then
        for i in [fromLine:l.number+1] do result := result.insert i
      begin := none
  return result

/-- Preserve the original line numbers in both halves. Only the ordinary
    LLVM half is passed to the linker. Keep the names that boot actually
    references so an internal definition cannot satisfy a cross-file use. -/
@[export llvos_link_parts]
def linkParts (text : String) : Except String (String × String × String) := do
  let lines := Parser.tokenize (Reader.visible text)
  let isBoot := fun (l : Line) => l.words.take 3 == ["define", "llo", "@boot"]
  let (before, rest) := lines.span (fun l => !isBoot l)
  let start :: rest := rest | throw "missing define llo @boot"
  if rest.any isBoot then throw "multiple definitions of @boot"
  let (body, endLines) := rest.span (fun l => l.words != ["}"])
  let last :: after := endLines | throw "unterminated @boot"
  let mut keep := dialectLines (before ++ after) body
  for l in before do
    if ["system", "protocol"].contains (l.words.headD "") then keep := keep.insert l.number
  let mut entry := #[]
  let mut ir := #[]
  for (line, i) in (text.splitOn "\n").zipIdx 1 do
    let localLine := (start.number ≤ i && i ≤ last.number) || keep.contains i
    entry := entry.push (if localLine then line else "")
    ir := ir.push (if localLine then "" else line)
  return (String.intercalate "\n" entry.toList, String.intercalate "\n" ir.toList,
    String.intercalate "\n" ((calls body).map Prod.fst))

/-- Keep a repair suggestion for an unknown LLO operation. Some LLVM
    integer operations also fit the simple worker grammar and require the
    external reader even when the LLO parser calls them unknown. -/
private def workerError? (d : Diagnostic) (lines : List Line) : Option Diagnostic := do
  guard (d.code matches .unknownInstruction)
  let n ← d.line
  let l ← lines.find? (·.number == n)
  let _ :: "=" :: op :: _ := l.words | none
  guard (!["shl", "ashr", "udiv", "sdiv", "urem", "srem", "bitcast"].contains op)
  return d

/-- LLO-only files need no external LLVM reader. Otherwise remove exactly
    the top-level LLO lines, leaving blank lines at the original locations.
    The rest is one LLVM module, including unused helpers and metadata. -/
private def parseModule (text : String) (nativeBin : Option System.FilePath) : IO (Except Diagnostic Source) := do
  let legacy := Parser.parseWithReturn text
  if let .ok src := legacy then return .ok { source := src }
  let lines := Parser.tokenize (Reader.visible text)
  let (before, rest) := lines.span (fun l => l.words.take 3 != ["define", "llo", "@boot"])
  let start :: rest := rest | return legacy.map (fun s => { source := s })
  let parameters ← match bootParameters start with
    | .ok name => pure name
    | .error d => return .error d
  let (boot, ending) := rest.span (fun l => l.words != ["}"])
  let last :: after := ending | return legacy.map (fun s => { source := s })
  let directives := before.filter (fun l => ["protocol", "system"].contains (l.words.headD ""))
  let protocol := directives.filter (·.words.head? == some "protocol")
  let system := directives.filter (·.words.head? == some "system")
  let dialect := dialectLines (before ++ after) boot
  -- Preserve the precise shift diagnostic only for an LLO definition or
  -- a worker that boot uses. Unrelated LLVM helpers may shift by a register.
  if let .error d := legacy then
    if let some n := d.line then
      if d.code matches .invalidArgument then
        let head := (lines.takeWhile (·.number ≤ n)).reverse.find? (·.words.head? == some "define")
        let fn := head.bind fun l => l.words.find? (·.startsWith "@")
        if let some name := fn then
          if let some site := (calls boot).lookup name then
            return .error { d with reason := s!"{name} (called on line {site}): {d.reason}" }
        if dialect.contains n then return .error d
  let mut llvm := #[]
  let mut simple := #[]
  let mut layout := #[]
  for line in text.splitOn "\n", i in [1:(text.splitOn "\n").length+1] do
    let inside := start.number ≤ i && i ≤ last.number
    let directive := directives.any (·.number == i)
    llvm := llvm.push (if inside || directive || dialect.contains i then "" else line)
    simple := simple.push (if inside || protocol.any (·.number == i) then "" else line)
    layout := layout.push (if system.any (·.number == i) || dialect.contains i then line else "")
  let stub := "\ndefine llo @boot() {\nret void\n}\n"
  let body := Parser.bootLines boot
  let fallback ← match Parser.parse (String.intercalate "\n" simple.toList ++ stub) with
    | .ok base =>
      if parameters.isEmpty && protocol.isEmpty && !(body.any fun l => ["br", "switch"].contains (l.words.headD "")) then
        return legacy.map (fun s => { source := s })
      return .ok ⟨{ base with boot := body }, protocol, parameters, []⟩
    | .error d => pure (workerError? d lines)
  let parsed := Parser.parse (String.intercalate "\n" layout.toList ++ stub)
  let .ok base := parsed | return parsed.map (fun s => { source := s })
  let ir ← Reader.canonical (String.intercalate "\n" llvm.toList) fallback nativeBin
  return do
    let imported ← importUsed { base with boot := body } (← ir)
    return ⟨imported, protocol, parameters, []⟩

def parse (text : String) (nativeBin : Option System.FilePath := none) : IO (Except Diagnostic Source) := do
  let (rest, kernels) ← match SliceKernel.extract text with
    | .error d => return .error d
    | .ok pair => pure pair
  let parsed ← parseModule rest nativeBin
  return do
    let p ← parsed
    for (name, _) in kernels do
      if name == "@boot" || p.source.workers.any (·.1 == name) then
        throw <| diagnostic .duplicateName s!"duplicate worker or kernel {name}" [name]
    return {p with kernels}

end LLVOS.Mixed
