module

public import LLVOS.Parser
public import LLVOS.Checked

@[expose] public section

/-! The executable verifier and the transitions used by the ownership
    proofs. `step` includes name resolution. A standalone `execute` applies
    an already resolved instruction. Use `compile` or `verify` for admission. -/

namespace LLVOS

namespace Verify

inductive Binding where
  | field (id : Nat) (target : Target) (access : Access)
  | pending (id : Nat) (token : Completion) (destination : Access)
  | view (range : Slice)
  | window (id : Nat) (w : Window)
  | returned (id : Nat) (w : Window) -- closed handle, contribution pending epoch commit
  | consumed

def Binding.loan : Binding → Option Loan
  | .pending _ (.task v) _ => some ⟨v, .write⟩
  | .window _ w | .returned _ w => some ⟨w.view, w.right⟩
  | _ => none

/-- The next site is shared by allocations, asynchronous tickets and fields.
    Consumed names remain in scope to prevent rebinding. -/
structure Context where
  env : List (String × Binding) := []
  world : World := .cold
  next : Nat := 0

def Context.set (c : Context) (name : String) (b : Binding) : Context :=
  { c with env := (name, b) :: c.env.eraseP (·.1 == name) }

def Context.fresh (c : Context) (v : String) : Except String Unit := do
  Parser.name '%' v
  if ["%pid", "%nodes", "%rank", "%size", "%index"].contains v || (c.env.lookup v).isSome then
    throw s!"duplicate or reserved name {v}"

def Context.event (c : Context) (e : Event) : Except String Context := do
  let some w := c.world.step e | throw s!"invalid world transition {repr e}"
  return { c with world := w }

def Context.field (c : Context) (v : String) : Except String (Nat × Target × Access) := do
  match c.env.lookup v with
  | some (.field _ _ .released) => throw s!"use of released field {v}"
  | some (.field _ _ .writer) => throw s!"field {v} has an exclusive borrow"
  | some (.field id target access) => return (id, target, access)
  | _ => throw s!"expected a live field, got {v}"

def Context.access (c : Context) (v : String) (action : Action) : Except String Context := do
  let (id, t, a) ← c.field v
  let some a' := a.step action | throw s!"field {v} is still borrowed"
  return c.set v (.field id t a')

def Context.issue (c : Context) (v : String) (token : Completion) : Except String Context := do
  c.fresh v
  let c ← c.event .start
  let some dst := Access.owned.step .borrowWrite | throw "cannot reserve destination"
  let c := c.set v (.pending c.next token dst)
  return { c with next := c.next + 1 }

def Context.publish (c : Context) (id : Nat) (members : Target) (ready : Access)
    (dest : Option String) : Except String (Context × Op) := do
  let mut c := c
  if let some result := dest then
    c.fresh result
    c := c.set result (.field id members ready)
  return (c, .wait id members (dest.map fun _ => id))

def Context.wait (c : Context) (v : String) (dest : Option String) :
    Except String (Context × Op) := do
  let some (.pending id token dst) := c.env.lookup v | throw s!"no pending operation {v}"
  let some ready := dst.step .endWrite | throw "invalid pending destination"
  let mut c ← c.event .complete
  c := c.set v .consumed
  if let .task _ := token then
    if dest.isSome then throw "a memory task returns its loan without a result field"
    return (c, .memory (.awaitTask id))
  if let .request source := token then c ← c.access source .endRead
  c.publish id (match token with | .group t => t | _ => Target.all) ready dest

def target (layout : Layout) (s : String) : Except String Target := do
  if s == "all" then return .all
  let pid ← Parser.number s 2147483646
  if let .ring (.fixed m) := layout then
    if pid ≥ m then throw s!"logical process {pid} outside ring of size {m}"
  if let .grid rows cols .. := layout then
    if pid ≥ rows * cols then throw s!"logical process {pid} outside grid of size {rows * cols}"
  return .one pid

def argument (c : Context) (t : Target) (s : String) : Except String Arg := do
  match s with
  | "%pid" => return .pid
  | "%nodes" => return .nodes
  | "%rank" => return .rank
  | "%size" => return .size
  | _ =>
    if s.startsWith "%" then
      let (id, domain, _) ← c.field s
      unless domain == .all || domain == t do throw s!"field {s} does not cover spawn target"
      return .field id
    return .lit (← Parser.literal s)

def conflicts (loan : Loan) (entry : String × Binding) : Bool :=
  entry.2.loan.any fun held => !loan.compatible held

def Context.available (c : Context) (loan : Loan) : Except String Unit := do
  let some (name, b) := c.env.find? (conflicts loan) | return ()
  if let .returned .. := b then
    throw s!"range still belongs to the uncommitted accumulation epoch of {name}"
  let action := match b with | .window .. => "close" | _ => "wait"
  throw s!"range [{loan.view.first},{loan.view.stop}) conflicts with {name}. Use '{action} {name}' first"

def Context.view (c : Context) (v : String) : Except String Slice := do
  let some (.view x) := c.env.lookup v | throw s!"expected a live region or slice, got {v}"
  return x

def Context.window (c : Context) (v : String) (right : Right) :
    Except String (Nat × Window) := do
  let some (.window id w) := c.env.lookup v | throw s!"expected an open window, got {v}"
  unless w.right == right do throw s!"incorrect access right for window {v}"
  return (id, w)

def Context.define (c : Context) (name : String) (b : Binding) : Except String Context := do
  c.fresh name
  return { c.set name b with next := c.next + 1 }

/-- The first additive borrow issues an identity. Further contributors on
    this allocation join that epoch until the last handle closes. -/
def Context.epoch (c : Context) (region : Nat) : Nat :=
  (c.env.findSome? fun (_, b) => match b with
    | .window _ w => if w.view.region == region then w.right.group? else none
    | _ => none).getD c.next

def Binding.settle (group : Nat) : Binding → Binding
  | .returned id w =>
    if w.right.group? == some group then .consumed else .returned id w
  | b => b

def Context.settle (c : Context) (group : Nat) : Context :=
  { c with env := c.env.map fun (name, b) => (name, b.settle group) }

def openInGroup (group : Nat) (entry : String × Binding) : Bool :=
  match entry.2 with
  | .window _ other => other.right.group? == some group
  | _ => false

def Context.close (c : Context) (win : String) : Except String (Context × Op) := do
  let some (.window id w) := c.env.lookup win | throw s!"expected an open window, got {win}"
  let c ← c.event .complete
  let c := c.set win .consumed
  let some group := w.right.group? | return (c, .memory (.close id true))
  if c.env.any (openInGroup group) then
    return (c.set win (.returned id w), .memory (.close id false))
  return (c.settle group, .memory (.close id true))

/-- A slice relative to a particular named owner, in i64 words. -/
def Within (child parent : Slice) : Prop :=
  child.region = parent.region ∧ child.total = parent.total ∧ child.shared = parent.shared ∧
  parent.first ≤ child.first ∧ child.stop ≤ parent.stop ∧ 0 < child.count

structure Selection (parent : Slice) where
  window : Window
  within : Within window.view parent

def selectRange (v : Slice) (args : List String) :
    Except String ({ x : Slice // Within x v } × List String) := do
  if let "from" :: start :: "count" :: length :: rest := args then
    let i ← Parser.number start v.count
    let n ← Parser.number length v.count
    if h : 0 < n ∧ i + n ≤ v.count then
      return (⟨{ v with first := v.first + i, count := n },
        by simp [Within, Slice.stop, h.1, h.2, Nat.add_assoc]⟩, rest)
    throw "window outside borrowed range"
  if h : 0 < v.count then
    return (⟨v, by simp [Within, h]⟩, args)
  throw "empty window"

def windowSpec (c : Context) (layout : Layout) (v : Slice) (access : String)
    (args : List String) : Except String (Selection v) := do
  let right : Right ← match access with
    | "read" => pure .read
    | "write" => pure .write
    | "add" => pure (.accumulate (c.epoch v.region))
    | _ => throw "expected read, write or add"
  let (range, rest) ← selectRange v args
  let "on" :: who :: rest := rest | throw "expected 'on PID' after window range"
  let user ← target layout who
  let route ← match rest with
    | [] => pure Route.auto
    | ["via", "local"] => pure Route.localOnly
    | ["via", "messages"] => pure Route.messages
    | ["via", "rma"] => pure Route.rma
    | ["via", "shared"] => pure Route.shared
    | _ => throw "expected via local, shared, rma or messages"
  let w : Window := ⟨range.val, user, right, route⟩
  w.checkMode
  return ⟨w, range.property⟩

/-- One source instruction. Partition changes have no numeric opcode.
    Resolve expressions before changing the environment. -/
inductive Instruction where
  | split (left right src cut : String)
  | merge (dst left right : String)
  | alloc (dst : String) (n : Nat) (shared : Bool)
  | launch (job src : String) (worker : Nat) (value : Option UInt64)
  | borrow (dst src access : String) (args : List String)
  | close (name : String)
  | release (name : String)
  | spawn (job : String) (worker : Nat) (arg : Arg) (t : Target)
  | exchange (job src : String) (field : Nat) (dir : Direction)
  | wait (job : String) (dest : Option String)
  | reduce (dest : String) (field : Nat)
  | print (field : Nat)
  | sum (dest : String) (handle : Nat) (user : Target)
  | put (handle : Nat) (value : UInt64)
  | add (handle : Nat) (users : Target) (arg : Arg)

def resolve (p : Parser.Source) (c : Context) (words : List String) :
    Except String Instruction := do
  match words with
  | [a, ",", b, "=", "split", src, "at", k] => return .split a b src k
  | [dest, "=", "merge", a, ",", b] => return .merge dest a b
  | [v, "=", alloc, "i64", count, "across", "all"] =>
    unless alloc == "alloc" || alloc == "alloc.shared" do throw s!"unknown allocator {alloc}"
    return .alloc v (← Parser.number count (2^60-1)) (alloc == "alloc.shared")
  | [v, "=", "launch", fn, "(", "i64", x, ")", "write", dst] =>
    let some k := p.workers.findIdx? (·.1 == fn) | throw s!"unknown worker {fn}"
    let arg ← if x == "%index" then pure none else do pure (some (← Parser.literal x))
    return .launch v dst k arg
  | v :: "=" :: "borrow.window" :: access :: src :: rest =>
    return .borrow v src access rest
  | [v, "=", "window.sum", "i64", win] =>
    let (id, w) ← c.window win .read
    return .sum v id w.user
  | ["window.put", "i64", value, "to", win] =>
    let (id, _) ← c.window win .write
    return .put id (← Parser.literal value)
  | ["window.add", "i64", value, "to", win] =>
    let some (.window id w) := c.env.lookup win | throw s!"expected an open window, got {win}"
    unless w.right.group?.isSome do throw s!"expected an additive window, got {win}"
    return .add id w.user (← argument c w.user value)
  | ["close", win] => return .close win
  | [v, "=", "spawn", fn, "(", "i64", x, ")", "on", place] =>
    let some worker := p.workers.findIdx? (·.1 == fn) | throw s!"unknown worker {fn}"
    let t ← target p.system place
    return .spawn v worker (← argument c t x) t
  | [v, "=", "wait", group] => return .wait group (some v)
  | ["wait", group] => return .wait group none
  | v :: "=" :: "iexchange" :: "i64" :: src :: "to" :: dir :: more =>
    if let .flat := p.system then throw "exchange needs a ring or grid topology"
    let (id, t, _) ← c.field src
    unless t == .all do throw "exchange requires one value per logical node"
    let dir ← match dir with
      | "next" => pure Direction.next
      | "prev" => pure Direction.prev
      | "north" => pure Direction.north
      | "south" => pure Direction.south
      | "west" => pure Direction.west
      | "east" => pure Direction.east
      | _ => throw "unknown exchange direction"
    unless p.system.directions.contains dir do throw "direction outside system topology"
    unless more == [] || more == ["via", "host"] do throw "v0.1.0 supports CPU exchange only"
    return .exchange v src id dir
  | [v, "=", "reduce.add", "i64", src] =>
    let (id, t, _) ← c.field src
    unless t == .all do throw "reduce requires one value per logical node"
    return .reduce v id
  | ["print", "i64", field] => return .print (← c.field field).1
  | ["release", field] => return .release field
  | _ =>
    if words.contains "split" || words.contains "merge" then throw "malformed split or merge"
    throw "unsupported or malformed process instruction"

/-- Apply precisely one checked source step, including erased operations. -/
def execute (layout : Layout) (c : Context) : Instruction → Except String (Context × Option Op)
  | .split a b src k => do
    let v ← c.view src
    c.available ⟨v, .write⟩
    let n ← Parser.number k v.count
    unless 0 < n && n < v.count do throw "split must create two nonempty views"
    c.fresh a
    c.fresh b
    if a == b then throw s!"duplicate or reserved name {b}"
    let c := (c.set src .consumed).set a (.view { v with count := n })
    return (c.set b (.view { v with first := v.first + n, count := v.count - n }), none)
  | .merge dest a b => do
    let x ← c.view a
    let y ← c.view b
    unless x.region == y.region && x.stop == y.first do
      throw "merge requires adjacent ordered slices of the same allocation"
    let v := { x with count := x.count + y.count }
    c.available ⟨v, .write⟩
    c.fresh dest
    return (((c.set a .consumed).set b .consumed).set dest (.view v), none)
  | .alloc v n shared => do
    if n == 0 then throw "empty allocation"
    let view := Slice.mk c.next n 0 n shared
    return (← c.define v (.view view), some (.memory (.alloc view)))
  | .launch v dst k arg => do
    let view ← c.view dst
    c.available ⟨view, .write⟩
    return (← c.issue v (.task view), some (.memory (.launch c.next view k arg)))
  | .borrow v src access args => do
    let view ← c.view src
    let selection ← windowSpec c layout view access args
    let w := selection.window
    c.available ⟨w.view, w.right⟩
    let c ← c.event .start
    return (← c.define v (.window c.next w), some (.memory (.borrow c.next w)))
  | .close win => do
    let (c, op) ← c.close win
    return (c, some op)
  | .release field => do
    if let some (.view view) := c.env.lookup field then
      unless view.first == 0 && view.count == view.total do
        throw "merge the complete allocation before releasing it"
      c.available ⟨view, .write⟩
      return (c.set field .consumed, some (.memory (.free view.region)))
    let (id, _, _) ← c.field field
    return (← c.access field .release, some (.release id))
  | .spawn v k a t => do
    return (← c.issue v (.group t), some (.spawn c.next k a t))
  | .exchange v src id dir => do
    let c ← c.access src .borrowRead
    return (← c.issue v (.request src), some (.exchange c.next id dir))
  | .wait group dest => do
    let (c, op) ← c.wait group dest
    return (c, some op)
  | .reduce v id => do
    return (← c.define v (.field c.next (.one 0) .owned), some (.reduce c.next id))
  | .print id => .ok (c, some (.print id))
  | .sum v id t => do
    return (← c.define v (.field c.next t .owned), some (.memory (.sum id c.next)))
  | .put id value => .ok (c, some (.memory (.put id value)))
  | .add id users arg => .ok (c, some (.memory (.add id users arg)))

/-- The context after a source prefix and the exact numeric prefix it
    emitted. In particular the context can change without growing `code`. -/
structure State where
  context : Context
  code : Array Op := #[]

def State.record (s : State) (r : Context × Option Op) : State :=
  ⟨r.1, match r.2 with | some op => s.code.push op | none => s.code⟩

def step (source : Parser.Source) (s : State) (line : Parser.Line) : Except String State :=
  line.check do
    let instr ← resolve source s.context line.words
    return s.record (← execute source.system s.context instr)

def run (source : Parser.Source) : State → List Parser.Line → Except String State
  | s, [] => .ok s
  | s, line :: rest => (step source s line).bind fun t => run source t rest

/-- Definitionally the result of `Context.event {} .init` with empty code. -/
def initial : State := ⟨{ world := .active 0 }, #[]⟩

def Context.shutdown (ctx : Context) : Except String Unit := do
  let mut c ← ctx.event .drain
  for (name, binding) in c.env do
    match binding with
    | .pending .. => throw s!"unjoined operation {name} at ret void"
    | .returned .. => throw s!"uncommitted contributions from {name} at ret void"
    | .window .. => throw s!"unclosed window {name} at ret void"
    | .view .. => throw s!"unreleased allocation or slice {name} at ret void"
    | .field _ _ .owned => c ← c.access name .release
    | .field _ _ .released | .consumed => pure ()
    | .field .. => throw s!"live borrow of {name} at ret void"
  c ← c.event .finalize
  let _ ← c.event .close
  return ()

def finish (source : Parser.Source) (s : State) : Except String CheckedProgram := do
  s.context.shutdown
  Program.check ⟨source.system, source.workers.map Prod.snd, s.code, none⟩

def verify (source : Parser.Source) : Except String CheckedProgram := do
  finish source (← run source initial source.boot)

end Verify

def compile (source : String) : Except String CheckedProgram :=
  Parser.parse source >>= Verify.verify

end LLVOS
