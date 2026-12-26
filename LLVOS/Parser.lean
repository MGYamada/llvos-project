module

public import LLVOS.IR

public section

namespace LLVOS.Parser

structure Line where
  number : Nat
  words : List String
  deriving Repr

@[expose] def Line.check (l : Line) (result : Except String α) : Except String α :=
  result.mapError fun message => s!"line {l.number}: {message}"

def tokenize (source : String) : List Line := Id.run do
  let mut lines := #[]
  for (line, number) in (source.splitOn "\n").zipIdx 1 do
    let mut body := (line.splitOn ";").headD ""
    for c in ["(", ")", ",", "=", "{", "}"] do
      body := body.replace c (" " ++ c ++ " ")
    let words := (body.splitToList Char.isWhitespace).filter (· != "")
    unless words.isEmpty do lines := lines.push (Line.mk number words)
  return lines.toList

def name (sigil : Char) (s : String) : Except String Unit := do
  let c :: x :: xs := s.toList | throw s!"invalid identifier '{s}'"
  unless c == sigil && (x.isAlpha || x == '_') &&
      xs.all (fun ch => ch.isAlphanum || ch == '_' || ch == '.') do
    throw s!"invalid identifier '{s}'"

def number (s : String) (limit : Nat) : Except String Nat := do
  let some x := s.toNat? | throw s!"expected an unsigned integer, got '{s}'"
  if x > limit then throw s!"integer '{s}' exceeds {limit}"
  return x

def literal (s : String) : Except String UInt64 := do
  return (← number s (2^64-1)).toUInt64

private def layout : List String → Except String Layout
  | ["system", id, "=", "flat"] => do
    name '@' id
    return .flat
  | ["system", id, "=", "ring", count] => do
    name '@' id
    if count == "%size" then return .ring .world
    let m ← number count 2147483647
    if m == 0 then throw "ring size must be positive"
    return .ring (.fixed m)
  | "system" :: id :: "=" :: "grid" :: rows :: cols :: options => do
    name '@' id
    let r ← number rows 2147483647
    let c ← number cols 2147483647
    unless 0 < r * c && r * c ≤ 2147483647 do throw "invalid grid size"
    let (vertical, horizontal) ← match options with
      | [] => pure (false, false)
      | ["periodic", "rows"] => pure (true, false)
      | ["periodic", "cols"] => pure (false, true)
      | ["periodic", "both"] => pure (true, true)
      | _ => throw "expected 'periodic rows', 'periodic cols' or 'periodic both'"
    return .grid r c vertical horizontal
  | _ => .error "expected a flat, ring COUNT or grid ROWS COLS system"

private def binary (s : String) : Except String Binary :=
  match s with
  | "add" => .ok .add
  | "sub" => .ok .sub
  | "mul" => .ok .mul
  | "and" => .ok .and
  | "or" => .ok .or
  | "xor" => .ok .xor
  | _ => .error s!"unsupported i64 operation '{s}'"

private def operand (env : List (String × Nat)) (s : String) : Except String Operand := do
  if s.startsWith "%" then
    let some i := env.lookup s | throw s!"unknown worker value {s}"
    return .reg i
  return .lit (← literal s)

private def worker (head : Line) (body : List Line) : Except String (String × Worker) := do
  let ["define", "i64", id, "(", "i64", arg, ")", "{"] := head.words
    | throw s!"line {head.number}: expected 'define i64 @name(i64 %arg)'"
  head.check (name '@' id)
  head.check (name '%' arg)
  let some ret := body.getLast? | throw s!"missing return in {id}"
  let mut env := [(arg, 0)]
  let mut code := #[]
  for line in body.dropLast do
    let [reg, "=", op, "i64", x, ",", y] := line.words
      | throw s!"line {line.number}: expected an i64 calculation"
    line.check (name '%' reg)
    if (env.lookup reg).isSome then throw s!"line {line.number}: duplicate worker value {reg}"
    let step ← line.check do
      return Calculation.mk (← binary op) (← operand env x) (← operand env y)
    code := code.push step
    env := (reg, code.size) :: env
  let ["ret", "i64", result] := ret.words | throw s!"line {ret.number}: expected 'ret i64 VALUE'"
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

/-- Parse pure workers first. Keep line numbers for the process verifier. -/
def parse (text : String) : Except String Source := do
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
    if boot.isSome then throw s!"line {line.number}: unexpected input after @boot"
    if line.words != ["}"] then
      current := current.push line
      continue
    let head :: body := current.toList | throw s!"line {line.number}: unexpected closing brace"
    current := #[]
    if head.words == ["define", "llo", "@boot", "(", ")", "{"] then
      unless (body.getLast?.map (·.words)) == some ["ret", "void"] do
        throw s!"line {line.number}: expected 'ret void' before closing @boot"
      boot := some (body.dropLast.flatMap expand)
    else
      let (id, code) ← worker head body
      if workers.any (·.1 == id) then throw s!"line {head.number}: duplicate worker {id}"
      workers := workers.push (id, code)
  unless current.isEmpty do throw "unterminated definition"
  let some body := boot | throw "missing definition of 'define llo @boot()'"
  return ⟨system, workers, body⟩

end LLVOS.Parser
