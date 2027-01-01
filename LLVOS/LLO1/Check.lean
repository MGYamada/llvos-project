module

public import LLVOS.LLO1.Program

public section

namespace LLVOS.LLO1
open SSA.Text (Names value)
open Parser (Line)

private def failAt (n : Nat) (msg : String) : Diagnostic :=
  (diagnostic .syntaxError msg).onLine n

private def symbol (name : String) : Except Diagnostic Unit := do
  Parser.name '@' name
  if name.startsWith "@llvos." || name.startsWith "@llvos_" || name.startsWith "@llvm." then
    throw <| diagnostic .invalidIdentifier s!"reserved symbol {name}"

/-- The library path only receives LLVM-verified, disassembled IR. Reject
    unsupported module constructs instead of erasing their semantics. -/
private def definitions (lines : List Line) (library : Bool) :
    Except Diagnostic (Array (Definition × Locations)) := do
  let mut out := #[]
  let mut head : Option Line := none
  let mut body := #[]
  let mut locs := #[]
  for line in lines do
    if let some h := head then
      if line.words == ["}"] then
        out := out.push (⟨h.words, body⟩, ⟨h.number, locs⟩)
        head := none
        body := #[]
        locs := #[]
      else
        if body.isEmpty && line.words == ["entry:"] then continue
        body := body.push line.words
        locs := locs.push line.number
    else
      if library && line.words.head? == some "source_filename" then continue
      unless line.words.head? == some "define" && line.words.getLast? == some "{" do
        throw <| failAt line.number "expected a function definition with an opening brace"
      if library && line.words[1]? != some "i64" then
        throw <| failAt line.number "expected an ordinary i64 calculation function"
      head := some line
  if let some h := head then throw <| failAt h.number "unterminated function"
  return out

def parse (text : String) (libraries : Array String := #[]) (selected : Option String := none) :
    Except Diagnostic Source := do
  let ⟨_, ["llo", gen]⟩ :: rest := Parser.tokenize text |
    throw <| diagnostic .syntaxError "expected 'llo 1'"
  unless gen == toString ABI.generation do throw <| diagnostic .syntaxError "unsupported LLO generation"
  let mut defs ← definitions rest false
  for lib in libraries do defs := defs ++ (← definitions (Parser.tokenize lib) true)
  let mut entries := #[]
  let mut kernels := #[]
  let mut functions := #[]
  let mut locations := []
  for (d, loc) in defs do
    let "define" :: kind :: name :: _ := d.header | throw <| failAt loc.header "malformed definition"
    (symbol name).mapError (·.onLine loc.header)
    if (locations.lookup name).isSome then throw <| failAt loc.header s!"duplicate definition {name}"
    locations := (name, loc) :: locations
    match kind with
    | "kernel" => kernels := kernels.push d
    | "i64" => functions := functions.push d
    | "llo" =>
      if selected.isNone || selected == some name then entries := entries.push d
    | _ => throw <| failAt loc.header s!"unsupported definition {kind}"
  let [entry] := entries.toList |
    throw <| diagnostic .invalidArgument (if entries.isEmpty then
      "missing selected distributed entry" else "select one entry with --entry=NAME")
  return ⟨⟨entry, kernels, functions⟩, locations⟩

private def located (loc : Locations) (i : Nat) (e : Except Diagnostic α) : Except Diagnostic α :=
  e.mapError fun d => match loc.body[i]? with | some n => d.onLine n | none => d

private def fresh (used : Names) (name : String) : Except Diagnostic Unit := do
  Parser.name '%' name
  if used.contains name then throw <| diagnostic .duplicateName s!"duplicate SSA name {name}"

private def expression (regs : Names) (slice : Option String) (functions : Array Function)
    (rhs : List String) : Except Diagnostic Expr := do
  match rhs with
  | ["load", "i64", owner, ",", "%index"] =>
    unless slice == some owner do throw <| diagnostic .invalidReference s!"invalid slice {owner}"
    return .old
  | ["call", "i64", fn, "(", "i64", x, ")"] =>
    let some idx := functions.findIdx? (·.name == fn) |
      throw <| diagnostic .unknownWorker s!"unresolved i64 function {fn}"
    return .call idx (← value regs 64 x)
  | [op, "i64", x, ",", y] =>
    let some code := SSA.Text.binary? op | throw <| diagnostic .unknownInstruction s!"unsupported {op}"
    if ["shl", "lshr", "ashr"].contains op then
      throw <| diagnostic .unknownInstruction "checked shifts are not yet supported"
    return .binary code (← value regs 64 x) (← value regs 64 y)
  | _ => throw <| diagnostic .syntaxError "expected a straight-line i64 calculation"

private def checkFunction (d : Definition) (loc : Locations) (kernel : Bool)
    (functions : Array Function) : Except Diagnostic Function := do
  let (name, arg) ← match d.header with
    | ["define", "kernel", name, "(", "&mut", "[i64]", arg, ")", "{"] =>
      if kernel then pure (name, arg) else throw <| failAt loc.header "unexpected kernel"
    | ["define", "i64", name, "(", "i64", arg, ")", "{"] =>
      if !kernel then pure (name, arg) else throw <| failAt loc.header "expected kernel"
    | _ => throw <| failAt loc.header "expected one &mut [i64] kernel argument or one i64 function argument"
  symbol name
  Parser.name '%' arg
  if kernel && arg == "%index" then throw <| failAt loc.header "reserved kernel index"
  let mut regs : Names := {}
  if kernel then
    regs := (regs.insert "%index" 0).insert (arg ++ ".len") 1
  else regs := regs.insert arg 0
  let mut body := #[]
  for words in d.body, i in [:d.body.size] do
    if i + 1 == d.body.size then
      let ["ret", "i64", result] := words | throw <| failAt (loc.body[i]?.getD 0) "expected ret i64"
      return ⟨name, body, ← located loc i (value regs 64 result)⟩
    let dst :: "=" :: rhs := words | throw <| failAt (loc.body[i]?.getD 0) "expected SSA definition"
    located loc i (fresh regs dst)
    if dst == arg then throw <| failAt (loc.body[i]?.getD 0) "duplicate parameter"
    let e ← located loc i (expression regs (if kernel then some arg else none) functions rhs)
    regs := regs.insert dst (body.size + if kernel then 3 else 1)
    body := body.push e
  throw <| failAt loc.header "empty function"

private structure State where
  names : Names := {}
  scalars : Names := {}
  owners : Names := {}
  -- One exclusive output per launch in the initial subset.
  pending : List (String × (Nat × Nat)) := []
  consumed : List String := []

private def State.available (s : State) (x : String) : Except Diagnostic Nat := do
  let some id := s.owners[x]? | throw <| diagnostic .invalidReference s!"not a live allocation: {x}"
  if s.pending.any (fun t => t.2.2 == id) then
    throw <| diagnostic .loanConflict s!"{x} has an outstanding mutable borrow"
  return id

private def step (s : State) (kernels : Array Function) (base i : Nat)
    (ws : List String) : Except Diagnostic (State × Action) := do
  let mut t := s
  if let dst :: "=" :: _ := ws then
    fresh s.names dst
    t := { s with names := s.names.insert dst i }
  match ws with
  | dst :: "=" :: "alloc" :: "i64" :: n :: rest =>
    let len ← value s.scalars 64 n
    if let .reg j := len then
      if j >= base then throw <| diagnostic .invalidArgument "allocation length must be known at startup"
    if let .lit x := len then
      if x == 0 || x.toNat >= 2^63 then throw <| diagnostic .invalidRange "invalid allocation length"
    let init ← match rest with
      | [] => pure (.lit 0)
      | ["init", v] => value s.scalars 64 v
      | _ => throw <| diagnostic .syntaxError "expected alloc i64 length [init value]"
    return ({t with owners := t.owners.insert dst i}, .alloc len init)
  | [dst, "=", "launch", fn, "(", x, ")"] =>
    let some k := kernels.findIdx? (·.name == fn) | throw <| diagnostic .unknownWorker s!"unknown kernel {fn}"
    let owner ← s.available x
    return ({t with pending := (dst, i, owner) :: t.pending}, .launch k owner)
  | ["wait", ticket] =>
    let some (id, _) := s.pending.lookup ticket |
      if s.consumed.contains ticket then throw <| diagnostic .alreadyWaited s!"ticket {ticket} already waited"
      else throw <| diagnostic .unknownTicket s!"unknown ticket {ticket}"
    return ({t with pending := t.pending.filter (·.1 != ticket), consumed := ticket :: t.consumed}, .wait id)
  | [dst, "=", "load", "i64", x, ",", index] =>
    let owner ← s.available x
    return ({t with scalars := t.scalars.insert dst (base + i)}, .load owner (← value s.scalars 64 index))
  | ["release", x] =>
    let owner ← s.available x
    return ({t with owners := s.owners.erase x}, .release owner)
  | ["ret", "i64", _] | ["ret", "void"] =>
    unless s.pending.isEmpty do throw <| diagnostic .unjoinedOperation "unconsumed launch ticket"
    unless s.owners.isEmpty do throw <| diagnostic .unreleasedAllocation "allocation not released"
    if let ["ret", "i64", x] := ws then return (s, .ret (some (← value s.scalars 64 x)))
    return (s, .ret none)
  | _ => throw <| diagnostic .unknownInstruction "unsupported LLO 1 entry instruction"

def check (source : Source) : Except Diagnostic Program := do
  let im := source.image
  let mut names := []
  for d in #[im.entry] ++ im.functions ++ im.kernels do
    let some name := d.header[2]? | throw <| diagnostic .syntaxError "missing definition name"
    symbol name
    if names.contains name then throw <| diagnostic .duplicateName s!"duplicate definition {name}"
    names := name :: names
  let loc := fun (d : Definition) => (source.locations.lookup (d.header[2]?.getD "")).getD {}
  let mut functions := #[]
  for d in im.functions do
    functions := functions.push (← checkFunction d (loc d) false #[])
  let mut kernels := #[]
  for d in im.kernels do
    kernels := kernels.push (← checkFunction d (loc d) true functions)
  let d := im.entry
  let l := loc d
  let "define" :: "llo" :: name :: "(" :: tail := d.header | throw <| failAt l.header "expected define llo"
  let "{" :: count :: "system" :: ")" :: rev := tail.reverse | throw <| failAt l.header "expected system count"
  let mut params := #[]
  let mut regs : Names := {}
  unless rev.isEmpty do
    for pair in rev.reverse.splitOn "," do
      let ["i64", arg] := pair | throw <| failAt l.header "expected i64 parameter"
      fresh regs arg
      if arg == "%size" then throw <| failAt l.header "reserved MPI size"
      regs := regs.insert arg params.size
      params := params.push arg
  let config ← if count == "%size" then pure Count.size
    else if count.startsWith "%" then pure (Count.argument (← SSA.Text.lookup regs count))
    else do
      let n ← Parser.number count (2^31-1)
      if n == 0 then throw <| failAt l.header "logical process count must be positive"
      pure (Count.fixed n)
  regs := regs.insert "%size" params.size
  let mut s : State := {names := regs, scalars := regs}
  let mut actions := #[]
  for ws in d.body, i in [:d.body.size] do
    let (next, act) ← located l i (step s kernels regs.size i ws)
    if let .ret _ := act then
      unless i + 1 == d.body.size do throw <| failAt (l.body[i]?.getD 0) "instruction after ret"
    actions := actions.push act
    s := next
  unless actions.back? matches some (.ret _) do throw <| failAt l.header "missing entry ret"
  return ⟨name, params, config, functions, kernels, actions⟩

end LLVOS.LLO1
