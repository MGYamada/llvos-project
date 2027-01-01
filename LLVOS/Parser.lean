module

public import LLVOS.FloatLiteral
import Std.Data.HashMap.Basic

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

/-- The source and template readers reserve the same built-in names. -/
def parameterName (arg : String) : Except Diagnostic Unit := do
  name '%' arg
  if ["%rank", "%size", "%nodes", "%pid", "%index"].contains arg then
    throw <| diagnostic .duplicateName s!"reserved @boot parameter {arg}" [arg]

def number (s : String) (limit : Nat) : Except Diagnostic Nat := do
  let some x := decimalNat? s | throw <| diagnostic .invalidNumber s!"expected an unsigned integer, got '{s}'"
  if x > limit then throw <| diagnostic .invalidNumber s!"integer '{s}' exceeds {limit}"
  return x

def literal (s : String) : Except Diagnostic UInt64 := do
  return (← number s (2^64-1)).toUInt64

def scalarType : String → Except Diagnostic ScalarType
  | "i64" => .ok .i64
  | "f32" => .ok .f32
  | "f64" => .ok .f64
  | ty => .error <| diagnostic .typeMismatch s!"unknown scalar type '{ty}'" []
      (some "Use i64, float or double")

def typedLiteral (ty : ScalarType) (s : String) : Except Diagnostic UInt64 :=
  if ty.isFloat then floatLiteral ty s
  else (literal s).mapError fun d =>
    { d with suggestion := some "Use an unsigned decimal integer in 0..18446744073709551615" }

def requireType (expected actual : ScalarType) (site : String) (names : List String := []) :
    Except Diagnostic Unit := do
  unless actual == expected do
    let hint := match expected, actual with
      | .i64, _ => "Use an i64 value"
      | _, .i64 => s!"Use a {expected.llvm} value or convert i64 with 'uitofp' in a worker"
      | .f64, _ => "Use a double value or widen float with 'fpext' in a worker"
      | .f32, _ => "Use a float value or narrow double with 'fptrunc' in a worker"
    throw <| diagnostic .typeMismatch s!"type mismatch for {site}: expected {expected.llvm}, got {actual.llvm}"
      names (some hint)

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

private def binary (s : String) (ty : ScalarType) : Except Diagnostic Binary :=
  match s with
  | "add" => .ok .add
  | "sub" => .ok .sub
  | "mul" => .ok .mul
  | "and" => .ok .and
  | "or" => .ok .or
  | "xor" => .ok .xor
  | "udiv" => .ok .udiv
  | "urem" => .ok .urem
  | "lshr" => .ok .lshr
  | "eq" => .ok .eq
  | "ult" => .ok .ult
  | _ =>
    let ops := if ty.isFloat then "'fadd', 'fsub', 'fmul', 'fdiv', 'sqrt'"
      else "'add', 'sub', 'mul', 'and', 'or', 'xor', 'lshr', 'eq', 'ult', 'udiv', 'urem'"
    .error <| diagnostic .unknownInstruction s!"unsupported {ty} operation '{s}'" []
      (some s!"Expected one of {ops}")

private abbrev Registers := List (String × Operand × ScalarType)

private def operand (env : Registers) (ty : ScalarType) (s : String) : Except Diagnostic Operand := do
  if s.startsWith "%" then
    let some (i, actual) := env.lookup s |
      throw <| diagnostic .invalidReference s!"unknown worker value {s}" [s]
    requireType ty actual s [s]
    return i
  return .lit (← typedLiteral ty s)

def fpOp? : String → Option FPOp
  | "fadd" => some .add
  | "fsub" => some .sub
  | "fmul" => some .mul
  | "fdiv" => some .div
  | _ => none

def shiftError (dst op ty x y : String) (bits : Nat) : Diagnostic :=
  let range := s!"0..{bits-1}"
  let problem := if y.startsWith "%" then s!"register {y} is not a literal shift count"
    else s!"shift count {y} is outside {range}"
  diagnostic .invalidArgument s!"{dst} = {op} {ty} {x}, {y} — {problem}" [dst, y]
    (some s!"Use a literal shift count in {range}, below the {bits}-bit operand width")

private def calculation (env : Registers) (dst : String) (rhs : List String) :
    Except Diagnostic (Calculation × ScalarType) := do
  if let op :: flag :: _ := rhs then
    if (fpOp? op).isSome && ["fast", "reassoc", "contract", "nnan", "ninf", "nsz", "arcp", "afn"].contains flag then
      throw <| diagnostic .malformedInstruction s!"unsupported floating-point flag '{flag}'" []
        (some s!"Remove '{flag}' and use '{op} TYPE VALUE, VALUE' to round each operation separately")
  if rhs.head? == some "select" then
    throw <| diagnostic .malformedInstruction "select requires an i1 condition" [dst]
      (some "Use an LLVM worker with 'icmp' or 'fcmp' and 'select i1', or a slice kernel")
  match rhs with
  | ["sqrt", ty, x] =>
    let ty ← scalarType ty
    unless ty.isFloat do throw <| diagnostic .typeMismatch "sqrt requires f32 or f64"
    return (.sqrt ty (← operand env ty x), ty)
  | ["fcmp", pred, ty, x, ",", y] =>
    -- Only diagnose LLO predicates here. An integer-signature LLVM
    -- worker can still contain a comparison of float or double literals.
    let ty ← scalarType ty
    unless ty.isFloat do throw <| diagnostic .typeMismatch s!"fcmp {pred} needs f32 or f64 operands"
    unless pred == "olt" do
      let hint := if pred == "ogt" then s!"Swap the operands and use 'fcmp olt {ty} {y}, {x}'"
        else "LLO workers support 'fcmp olt TYPE VALUE, VALUE'"
      throw <| diagnostic .invalidArgument s!"unsupported fcmp predicate '{pred}'" [x, y] (some hint)
    return (.olt ty (← operand env ty x) (← operand env ty y), .i64)
  | [op, ty, x, ",", y] =>
    let name := ty
    let ty ← scalarType ty
    if let some fp := fpOp? op then
      unless ty.isFloat do
        throw <| diagnostic .typeMismatch s!"{op} requires f32 or f64, got {ty}" []
          (some "Use floating operands or convert i64 with 'uitofp' first")
      return (.fp fp ty (← operand env ty x) (← operand env ty y), ty)
    let intOp ← binary op ty
    unless ty == .i64 do
      throw <| diagnostic .typeMismatch s!"{op} requires i64, got {ty}" []
        (some "Use i64 operands or a floating operation such as 'fadd', 'fsub', 'fmul' or 'fdiv'")
    let step := Calculation.binary intOp (← operand env ty x) (← operand env ty y)
    -- A call returning a literal is inlined as an alias. The source
    -- count must still be written as a literal, even for such a call.
    if intOp == .lshr && y.startsWith "%" then throw <| shiftError dst op name x y 64
    if intOp == .udiv || intOp == .urem then
      if y.startsWith "%" || !step.checkImmediate.isOk then
        throw <| diagnostic .invalidArgument s!"{op} requires a nonzero i64 literal divisor" [dst, y]
          (some "Use a nonzero i64 literal or a slice kernel for a checked dynamic divisor")
    else step.checkImmediate.mapError fun _ => shiftError dst op name x y 64
    return (step, ty)
  | [op, src, x, "to", dst] =>
    let src ← scalarType src
    let dst ← scalarType dst
    let valid ← match op with
      | "uitofp" => pure (src == .i64 && dst.isFloat)
      | "fpext" => pure (src == .f32 && dst == .f64)
      | "fptrunc" => pure (src == .f64 && dst == .f32)
      | _ =>
        throw <| diagnostic .unknownInstruction s!"unsupported conversion '{op}'" []
          (some "Use 'uitofp', 'fpext' or 'fptrunc'. Conversion to i64 is unavailable")
    unless valid do
      throw <| diagnostic .typeMismatch s!"invalid {op} conversion from {src} to {dst}" []
        (some "Use 'uitofp i64 VALUE to f32' or 'to f64', 'fpext f32 VALUE to f64', or 'fptrunc f64 VALUE to f32'")
    return (.cast src dst (← operand env src x), dst)
  | _ =>
    throw <| diagnostic .malformedInstruction "malformed worker calculation" []
      (some "Expected 'OP TYPE VALUE, VALUE' or 'CAST TYPE VALUE to TYPE'")

/-- Inline a checked straight-line body into a fresh register interval.
    A returned argument or literal is an alias, never a floating add by zero. -/
private def inlineCall (env : Registers) (workers : Array (String × Worker)) (base : Nat)
    (out fn ty x : String) : Except Diagnostic (Array Calculation × Operand × ScalarType) := do
  let input ← scalarType ty
  let output ← scalarType out
  unless input.isFloat || output.isFloat do
    throw <| diagnostic .malformedInstruction "use LLVM for integer helper calls"
  if fn == s!"@llvm.sqrt.{ty}" && input == output then
    throw <| diagnostic .unknownInstruction s!"{fn} is an LLVM intrinsic" [x]
      (some s!"Use 'sqrt {ty} {x}' here or call the intrinsic in an LLVM worker using {input.llvm}")
  let some (_, w) := workers.find? (·.1 == fn) |
    throw <| diagnostic .unknownWorker s!"missing local helper definition for {fn}" [fn]
  if !w.extra.isEmpty || w.graph?.isSome then
    throw <| diagnostic .typeMismatch s!"expected a single-argument LLO helper {fn}" [fn]
  requireType w.input input fn [fn]
  requireType w.output output fn [fn]
  let arg ← operand env input x
  let rename : Operand → Operand
    | .lit v => .lit v
    | .reg 0 => arg
    | .reg (i+1) => .reg (base + i)
  if base + w.body.size > 65537 then throw <| diagnostic .invalidArgument "expanded worker is too large"
  let body := w.body.map fun step => match step with
    | .binary op a b => Calculation.binary op (rename a) (rename b)
    | .fp op t a b => .fp op t (rename a) (rename b)
    | .olt t a b => .olt t (rename a) (rename b)
    | .sqrt t a => .sqrt t (rename a)
    | .cast s t a => .cast s t (rename a)
  return (body, rename w.result, output)

private def worker (workers : Array (String × Worker)) (head : Line) (body : List Line) : Except Diagnostic (String × Worker) := do
  let "define" :: outTy :: id :: "(" :: rest := head.words |
    throw <| (diagnostic .syntaxError "expected 'define TYPE @name(TYPE %arg) {'").onLine head.number
  let "{" :: ")" :: args := rest.reverse |
    throw <| (diagnostic .syntaxError "expected ')' and '{' in worker definition").onLine head.number
  let mut env : Registers := []
  let mut params := #[]
  for arg in args.reverse.splitOn "," do
    let [ty, x] := arg |
      throw <| (diagnostic .syntaxError "expected 'TYPE %arg' in worker definition").onLine head.number
    head.check (name '%' x)
    if (env.lookup x).isSome then
      throw <| (diagnostic .duplicateName s!"duplicate worker parameter {x}" [x]).onLine head.number
    let t ← head.check (scalarType ty)
    env := (x, .reg params.size, t) :: env
    params := params.push t
  let some input := params[0]? |
    throw <| (diagnostic .syntaxError "expected at least one worker parameter").onLine head.number
  let output ← head.check (scalarType outTy)
  head.check (name '@' id)
  let some ret := body.getLast? |
    throw <| (diagnostic .syntaxError s!"missing 'ret {output} VALUE' in {id}" [id]).onLine head.number
  let mut code := #[]
  for line in body.dropLast do
    let reg :: "=" :: rhs := line.words
      | throw <| (diagnostic .malformedInstruction "expected '%reg = OP TYPE ...'").onLine line.number
    line.check (name '%' reg)
    if (env.lookup reg).isSome then
      throw <| (diagnostic .duplicateName s!"duplicate worker value {reg}" [reg]).onLine line.number
    let base := code.size + params.size
    if let ["call", out, fn, "(", ty, x, ")"] := rhs then
      let (body, result, ty) ← line.check (inlineCall env workers base out fn ty x)
      code := code ++ body
      env := (reg, result, ty) :: env
    else
      let (step, ty) ← line.check (calculation env reg rhs)
      code := code.push step
      env := (reg, .reg base, ty) :: env
  let ["ret", ty, result] := ret.words |
    throw <| (diagnostic .syntaxError s!"expected 'ret {output} VALUE'").onLine ret.number
  let ty ← ret.check (scalarType ty)
  ret.check (requireType output ty s!"return from {id}" [id])
  return (id, ⟨code, ← ret.check (operand env output result), input, output, none, params.extract 1⟩)

structure Source where
  system : Layout
  workers : Array (String × Worker)
  boot : List Line

/-- The four tickets always occur in row-negative, row-positive,
    column-negative, column-positive order. Keep the original line number
    on every expansion, including a direction with no active neighbors. -/
private def expand (line : Line) : List Line :=
  match line.words with
  | a :: "," :: b :: "," :: c :: "," :: d :: "=" :: "iexchange" :: ty :: src ::
      "to" :: "neighbors" :: rest =>
    [(a, "north"), (b, "south"), (c, "west"), (d, "east")].map fun (ticket, dir) =>
      { line with words := [ticket, "=", "iexchange", ty, src, "to", dir] ++ rest }
  | _ => [line]

/-- Recognize bulk arguments before name resolution. The graph parser
    substitutes the unspellable uniform marker only for actual registers. -/
structure BulkArg where
  ty : String
  kind : Element
  value : String

structure Bulk where
  job : String
  fn : String
  args : Array BulkArg
  dst : String

def bulk? (words : List String) : Option Bulk := do
  let job :: "=" :: "launch" :: fn :: "(" :: rest := words | none
  let dst :: "write" :: ")" :: rev := rest.reverse | none
  let mut args := #[]
  for p in rev.reverse.splitOn "," do
    let a ← match p with
      | [ty, "element", src] => some (BulkArg.mk ty (if src == dst then .output else .element) src)
      | [ty, "neighbors", src] => some (BulkArg.mk ty .neighbors src)
      | [ty, "left", src] => some ⟨ty, .left, src⟩
      | [ty, "right", src] => some ⟨ty, .right, src⟩
      | [ty, x] =>
        let kind := if x == "%index" then Element.index
          else if x == "uniform register" then .uniform 0
          else if x == dst then .output
          else if x.startsWith "%" then .element
          else .literal 0
        some ⟨ty, kind, x⟩
      | _ => none
    args := args.push a
  guard (args.size > 1 || args.any (·.kind.halo) || rev.contains "element")
  return ⟨job, fn, args, dst⟩

def inputName (job : String) (i : Nat) : String :=
  if i == 0 then job else s!"{i} {job}"

/-- One halo loan is shared by all directional arguments. Other inputs
    use consecutive slots in reverse order so the first is next to the
    write ticket. An in-place element is covered by the write loan. -/
def Bulk.inputs (b : Bulk) (n : Nat) : Array Line := Id.run do
  let mut reads := #[]
  if let some a := b.args.find? (·.kind.halo) then reads := reads.push a.value
  for a in b.args do
    if a.kind == .element then reads := reads.push a.value
  return (reads.mapIdx fun i src => Line.mk n ["stencil input", inputName b.job i, src]).reverse

/-- Only normalize inside LLVOS extensions. Native LLVM workers must
    reach the LLVM reader with their original spelling and semantics. -/
def lloToken : String → String
  | "float" => "f32"
  | "double" => "f64"
  | other => other

def bootLines (lines : List Line) : List Line := Id.run do
  let mut out := #[]
  for line in lines do
    let line := { line with words := line.words.map lloToken }
    match line.words with
    | [dst, ",", scalar, "=", op, ty, src, "on", "all"] =>
      if !op.startsWith "reduce." then
        out := out.push line
        continue
      let root := "root " ++ dst
      out := out.push { line with words := [root, "=", op, ty, src] }
      out := out.push { line with words := ["broadcast root", dst, root, ty, scalar] }
      out := out.push { line with words := ["release", root] }
    | _ => for expanded in expand line do out := out.push expanded
  return out.toList

/-- Keep the actual return line for graph diagnostics, including when the
    source has trailing comments or no final newline. -/
def parseWithReturn (text : String) : Except Diagnostic Source := do
  let mut lines := tokenize text
  let mut system := Layout.flat
  if let first :: rest := lines then
    if first.words.head? == some "system" then
      system ← first.check (layout first.words)
      lines := rest
  let mut workers := #[("@identity", Worker.identity), ("@square", Worker.square), ("@fill", Worker.identity)]
  let mut pending : Array (Line × List Line) := #[]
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
      boot := some (bootLines body)
    else
      pending := pending.push (head, body)
  if let some head := current[0]? then
    throw <| (diagnostic .syntaxError "unterminated definition" [] (some "Expected '}'")).onLine head.number
  -- Resolve forward calls without recursively following user-provided names.
  -- Keep source order for all existing worker-only programs.
  for _ in [:pending.size] do
    let mut rest := #[]
    let mut deferred := none
    for (head, instructions) in pending do
      match worker workers head instructions with
      | .error d =>
        if d.code matches .unknownWorker then
          deferred := some d
          rest := rest.push (head, instructions)
        else throw d
      | .ok (id, code) =>
        if workers.any (·.1 == id) then
          throw <| (diagnostic .duplicateName s!"duplicate worker {id}" [id]).onLine head.number
        workers := workers.push (id, code)
    if rest.isEmpty then break
    if rest.size == pending.size then
      if let some d := deferred then
        throw { d with reason := d.reason ++ " or recursive worker call" }
    pending := rest
  let some body := boot |
    throw <| (diagnostic .syntaxError "missing definition of 'define llo @boot()'" ["@boot"]).onLine
      (text.splitOn "\n").length
  return ⟨system, workers, body⟩

/-- The straight-line proof API treats the final return as shutdown.
    Graph admission inserts the same reads after identifying registers
    and returns them according to the live loans at each wait. -/
def parseCore (text : String) : Except Diagnostic Source := do
  let src ← parseWithReturn text
  let mut jobs : Std.HashMap String Nat := {}
  let mut out := #[]
  for l in src.boot.dropLast do
    if let some b := bulk? l.words then
      let reads := b.inputs l.number
      jobs := jobs.insert b.job reads.size
      out := out ++ reads
    out := out.push l
    if let ["wait", job] := l.words then
      for i in [:jobs.getD job 0] do
        out := out.push { l with words := ["stencil return", inputName job i] }
      jobs := jobs.erase job
  return { src with boot := out.toList }

end LLVOS.Parser
