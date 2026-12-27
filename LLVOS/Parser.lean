module

public import LLVOS.IR
public import LLVOS.Diagnostic
import Std.Data.HashSet.Basic

public section

namespace LLVOS.Parser

structure Line where
  number : Nat
  words : List String
  deriving Repr

@[expose] def Line.check (l : Line) (result : Except Diagnostic α) : Except Diagnostic α :=
  result.mapError (·.onLine l.number)

def tokenize (source : String) : List Line := Id.run do
  let mut lines := #[]
  for (line, number) in (source.splitOn "\n").zipIdx 1 do
    let mut body := (line.splitOn ";").headD ""
    for c in ["(", ")", ",", "=", "{", "}"] do
      body := body.replace c (" " ++ c ++ " ")
    let words := (body.splitToList Char.isWhitespace).filter (· != "")
    unless words.isEmpty do lines := lines.push (Line.mk number words)
  return lines.toList

def name (sigil : Char) (s : String) : Except Diagnostic Unit := do
  let c :: x :: xs := s.toList | throw <| diagnostic .invalidIdentifier s!"invalid identifier '{s}'" [s]
  unless c == sigil && (x.isAlpha || x == '_') &&
      xs.all (fun ch => ch.isAlphanum || ch == '_' || ch == '.') do
    throw <| diagnostic .invalidIdentifier s!"invalid identifier '{s}'" [s]

def number (s : String) (limit : Nat) : Except Diagnostic Nat := do
  let some x := decimalNat? s | throw <| diagnostic .invalidNumber s!"expected an unsigned integer, got '{s}'"
  if x > limit then throw <| diagnostic .invalidNumber s!"integer '{s}' exceeds {limit}"
  return x

def literal (s : String) : Except Diagnostic UInt64 := do
  return (← number s (2^64-1)).toUInt64

private def layout : List String → Except Diagnostic Layout
  | ["system", id, "=", "flat"] => do
    name '@' id
    return .flat
  | ["system", id, "=", "ring", count] => do
    name '@' id
    if count == "%size" then return .ring .world
    let m ← number count 2147483647
    if m == 0 then throw <| diagnostic .invalidTarget "ring size must be positive"
    return .ring (.fixed m)
  | "system" :: id :: "=" :: "grid" :: rows :: cols :: options => do
    name '@' id
    let r ← number rows 2147483647
    let c ← number cols 2147483647
    unless 0 < r * c && r * c ≤ 2147483647 do throw <| diagnostic .invalidTarget "invalid grid size"
    let (vertical, horizontal) ← match options with
      | [] => pure (false, false)
      | ["periodic", "rows"] => pure (true, false)
      | ["periodic", "cols"] => pure (false, true)
      | ["periodic", "both"] => pure (true, true)
      | _ => throw <| diagnostic .syntaxError "expected 'periodic rows', 'periodic cols' or 'periodic both'"
    return .grid r c vertical horizontal
  | _ => .error <| diagnostic .syntaxError "expected a flat, ring COUNT or grid ROWS COLS system"

private def binary (s : String) : Except Diagnostic Binary :=
  match s with
  | "add" => .ok .add
  | "sub" => .ok .sub
  | "mul" => .ok .mul
  | "and" => .ok .and
  | "or" => .ok .or
  | "xor" => .ok .xor
  | "lshr" => .ok .lshr
  | "eq" => .ok .eq
  | "ult" => .ok .ult
  | _ => .error <| diagnostic .unknownInstruction s!"unsupported i64 operation '{s}'" []
      (some "Expected one of 'add', 'sub', 'mul', 'and', 'or', 'xor', 'lshr', 'eq', 'ult'")

private def operand (env : List (String × Nat)) (s : String) : Except Diagnostic Operand := do
  if s.startsWith "%" then
    let some i := env.lookup s | throw <| diagnostic .invalidReference s!"unknown worker value {s}" [s]
    return .reg i
  return .lit (← literal s)

private def worker (head : Line) (body : List Line) : Except Diagnostic (String × Worker) := do
  let ["define", "i64", id, "(", "i64", arg, ")", "{"] := head.words
    | throw <| (diagnostic .syntaxError "expected 'define i64 @name(i64 %arg) {'").onLine head.number
  head.check (name '@' id)
  head.check (name '%' arg)
  let some ret := body.getLast? |
    throw <| (diagnostic .syntaxError s!"missing 'ret i64 VALUE' in {id}" [id]).onLine head.number
  let mut env := [(arg, 0)]
  let mut code := #[]
  for line in body.dropLast do
    let [reg, "=", op, "i64", x, ",", y] := line.words
      | throw <| (diagnostic .malformedInstruction "expected '%reg = OP i64 VALUE, VALUE'").onLine line.number
    line.check (name '%' reg)
    if (env.lookup reg).isSome then
      throw <| (diagnostic .duplicateName s!"duplicate worker value {reg}" [reg]).onLine line.number
    let step ← line.check do
      let step := Calculation.mk (← binary op) (← operand env x) (← operand env y)
      step.checkShift.mapError (diagnostic .invalidArgument ·)
      return step
    code := code.push step
    env := (reg, code.size) :: env
  let ["ret", "i64", result] := ret.words |
    throw <| (diagnostic .syntaxError "expected 'ret i64 VALUE'").onLine ret.number
  return (id, ⟨code, ← ret.check (operand env result)⟩)

structure Source where
  system : Layout
  workers : Array (String × Worker)
  boot : List Line

/-- The four tickets always occur in row-negative, row-positive,
    column-negative, column-positive order. Keep the original line number
    on every expansion, including a direction with no active neighbors. -/
private def expand (line : Line) : List Line :=
  match line.words with
  | a :: "," :: b :: "," :: c :: "," :: d :: "=" :: "iexchange" :: "i64" :: src ::
      "to" :: "neighbors" :: rest =>
    [(a, "north"), (b, "south"), (c, "west"), (d, "east")].map fun (ticket, dir) =>
      { line with words := [ticket, "=", "iexchange", "i64", src, "to", dir] ++ rest }
  | _ => [line]

/-- A stencil owns two linear tickets. Markers containing spaces cannot
    be source tokens. Keep both steps at the original launch or wait line. -/
private def bootLines (lines : List Line) : List Line := Id.run do
  let mut jobs : Std.HashSet String := {}
  let mut out := #[]
  for line in lines do
    match line.words with
    | [job, "=", "launch", _, "(", "i64", "neighbors", src, ")", "write", _] =>
      jobs := jobs.insert job
      out := out.push { line with words := ["stencil input", job, src] }
      out := out.push line
    | ["wait", job] =>
      out := out.push line
      if jobs.contains job then
        out := out.push { line with words := ["stencil return", job] }
        jobs := jobs.erase job
    | _ => for expanded in expand line do out := out.push expanded
  return out.toList

/-- Parse pure workers first. Keep line numbers for the process verifier. -/
def parse (text : String) : Except Diagnostic Source := do
  let mut lines := tokenize text
  let mut system := Layout.flat
  if let first :: rest := lines then
    if first.words.head? == some "system" then
      system ← first.check (layout first.words)
      lines := rest
  let mut workers := #[("@identity", Worker.identity), ("@square", Worker.square), ("@fill", Worker.identity)]
  let mut current := #[]
  let mut boot := none
  for line in lines do
    if boot.isSome then
      throw <| (diagnostic .syntaxError "unexpected input after @boot").onLine line.number
    if line.words != ["}"] then
      current := current.push line
      continue
    let head :: body := current.toList |
      throw <| (diagnostic .syntaxError "unexpected closing brace").onLine line.number
    current := #[]
    if head.words == ["define", "llo", "@boot", "(", ")", "{"] then
      unless (body.getLast?.map (·.words)) == some ["ret", "void"] do
        throw <| (diagnostic .syntaxError "expected 'ret void' before closing @boot").onLine line.number
      boot := some (bootLines body.dropLast)
    else
      let (id, code) ← worker head body
      if workers.any (·.1 == id) then
        throw <| (diagnostic .duplicateName s!"duplicate worker {id}" [id]).onLine head.number
      workers := workers.push (id, code)
  if let some head := current[0]? then
    throw <| (diagnostic .syntaxError "unterminated definition" [] (some "Expected '}'")).onLine head.number
  let some body := boot |
    throw <| (diagnostic .syntaxError "missing definition of 'define llo @boot()'" ["@boot"]).onLine
      (text.splitOn "\n").length
  return ⟨system, workers, body⟩

end LLVOS.Parser
