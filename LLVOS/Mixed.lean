module

public import LLVOS.Reader
public import LLVOS.SSA.Inline
public import LLVOS.Verify

public section

namespace LLVOS.Mixed
open Parser (Line)

/-- Protocol declarations are not executable instructions. Boot retains
    all terminators, including the final ret, for control-flow validation. -/
structure Source where
  source : Parser.Source
  protocols : List Line := []

def Source.dynamic (s : Source) : Bool :=
  !s.protocols.isEmpty || s.source.boot.dropLast.any fun l =>
    match l.words with
    | [name] => name.endsWith ":"
    | "br" :: _ | "switch" :: _ | "ret" :: _ | "decide" :: _ => true
    | _ :: "=" :: op :: _ => SSA.Text.scalar op ||
        ["phi", "receive", "decide", "extract", "alloc.local", "local.load"].contains op
    | _ => false

def Source.linear (s : Source) : Except Diagnostics CheckedProgram := do
  unless s.source.boot.getLast?.map (·.words) == some ["ret", "void"] do
    throw (diagnostic .syntaxError "expected 'ret void' before closing @boot").single
  Verify.verify { s.source with boot := s.source.boot.dropLast }

private def calls (body : List Line) : List (String × Nat) :=
  body.filterMap fun l => match l.words with
    | _ :: "=" :: "spawn" :: fn :: _ | _ :: "=" :: "launch" :: fn :: _ => some (fn, l.number)
    | _ => none

private def importUsed (base : Parser.Source) (ir : String) : Except Diagnostic Parser.Source := do
  let used := calls base.boot
  let mut m : SSA.Inline.Module := {}
  let mut header : Option Line := none
  let mut body := #[]
  for l in Parser.tokenize ir do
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
private def dialectLines (lines : List Line) : Std.HashSet Nat := Id.run do
  let mut begin := none
  let mut dialect := false
  let mut result : Std.HashSet Nat := {}
  for l in lines do
    if l.words.head? == some "define" then
      begin := some l.number
      dialect := false
    let some fromLine := begin | continue
    if l.words.contains "f32" || l.words.contains "f64" ||
        (l.words[1]? == some "=" && l.words[2]?.any (["eq", "ult"].contains ·)) then dialect := true
    if l.words == ["}"] || l.words.getLast? == some "}" then
      if dialect then
        for i in [fromLine:l.number+1] do result := result.insert i
      begin := none
  return result

/-- Legacy files keep their Lean-only checker. Otherwise remove exactly
    the top-level LLO lines, leaving blank lines at the original locations.
    The rest is one LLVM module, including unused helpers and metadata. -/
def parse (text : String) : IO (Except Diagnostic Source) := do
  let legacy := Parser.parse text
  if let .ok src := legacy then
    let n := (text.splitOn "\n").length
    return .ok ⟨{ src with boot := src.boot ++ [⟨n-1, ["ret", "void"]⟩] }, []⟩
  let lines := Parser.tokenize (Reader.visible text)
  let (before, rest) := lines.span (fun l => l.words != ["define", "llo", "@boot", "(", ")", "{"])
  let start :: rest := rest | return legacy.map (fun s => ⟨s, []⟩)
  let (boot, ending) := rest.span (fun l => l.words != ["}"])
  let last :: after := ending | return legacy.map (fun s => ⟨s, []⟩)
  let directives := before.filter (fun l => ["protocol", "system"].contains (l.words.headD ""))
  let protocol := directives.filter (·.words.head? == some "protocol")
  let system := directives.filter (·.words.head? == some "system")
  let dialect := dialectLines (before ++ after)
  if !dialect.isEmpty then
    if let .error d := legacy then
      if d.code matches .invalidArgument then return .error d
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
  if let .ok base := Parser.parse (String.intercalate "\n" simple.toList ++ stub) then
    if protocol.isEmpty && !(body.any fun l => ["br", "switch"].contains (l.words.headD "")) then
      return legacy.map (fun s => ⟨s, []⟩)
    return .ok ⟨{ base with boot := body }, protocol⟩
  let parsed := Parser.parse (String.intercalate "\n" layout.toList ++ stub)
  let .ok base := parsed | return parsed.map (fun s => ⟨s, []⟩)
  let ir ← Reader.canonical (String.intercalate "\n" llvm.toList)
  return do
    let imported ← importUsed { base with boot := body } (← ir)
    return ⟨imported, protocol⟩

end LLVOS.Mixed
