module

public import LLVOS.Parser
public import LLVOS.Checked

public section

namespace LLVOS

namespace Verify

private inductive Binding where
  | field (id : Nat) (target : Target) (access : Access)
  | pending (id : Nat) (token : Completion) (destination : Access)
  | view (range : Slice)
  | window (id : Nat) (w : Window)
  | returned (w : Window) -- closed handle, contribution pending epoch commit
  | consumed

private def Binding.loan : Binding → Option Loan
  | .pending _ (.task v) _ => some ⟨v, .write⟩
  | .window _ w | .returned w => some ⟨w.view, w.right⟩
  | _ => none

private structure Context where
  env : List (String × Binding) := []
  world : World := .cold
  next : Nat := 0

private def Context.set (c : Context) (name : String) (b : Binding) : Context :=
  { c with env := (name, b) :: c.env.eraseP (·.1 == name) }

private def Context.fresh (c : Context) (v : String) : Except String Unit := do
  Parser.name '%' v
  if ["%pid", "%nodes", "%rank", "%size", "%index"].contains v || (c.env.lookup v).isSome then
    throw s!"duplicate or reserved name {v}"

private def Context.event (c : Context) (e : Event) : Except String Context := do
  let some w := c.world.step e | throw s!"invalid world transition {repr e}"
  return { c with world := w }

private def Context.field (c : Context) (v : String) : Except String (Nat × Target × Access) := do
  match c.env.lookup v with
  | some (.field _ _ .released) => throw s!"use of released field {v}"
  | some (.field _ _ .writer) => throw s!"field {v} has an exclusive borrow"
  | some (.field id target access) => return (id, target, access)
  | _ => throw s!"expected a live field, got {v}"

private def Context.access (c : Context) (v : String) (action : Action) : Except String Context := do
  let (id, t, a) ← c.field v
  let some a' := a.step action | throw s!"field {v} is still borrowed"
  return c.set v (.field id t a')

private def Context.issue (c : Context) (v : String) (token : Completion) : Except String Context := do
  c.fresh v
  let c ← c.event .start
  let some dst := Access.owned.step .borrowWrite | throw "cannot reserve destination"
  let c := c.set v (.pending c.next token dst)
  return { c with next := c.next + 1 }

private def Context.wait (c : Context) (v : String) (dest : Option String) :
    Except String (Context × Op) := do
  let some (.pending id token dst) := c.env.lookup v | throw s!"no pending operation {v}"
  let some ready := dst.step .endWrite | throw "invalid pending destination"
  let mut c ← c.event .complete
  c := c.set v .consumed
  if let .task _ := token then
    if dest.isSome then throw "a memory task returns its loan without a result field"
    return (c, .memory (.awaitTask id))
  if let .request source := token then c ← c.access source .endRead
  let t := match token with | .group t => t | _ => Target.all
  if let some result := dest then
    c.fresh result
    c := c.set result (.field id t ready)
  return (c, .wait id t (dest.map fun _ => id))

private def target (layout : Layout) (s : String) : Except String Target := do
  if s == "all" then return .all
  let pid ← Parser.number s 2147483646
  if let .ring (.fixed m) := layout then
    if pid ≥ m then throw s!"logical process {pid} outside ring of size {m}"
  return .one pid

private def argument (c : Context) (t : Target) (s : String) : Except String Arg := do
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

private def Context.available (c : Context) (loan : Loan) : Except String Unit := do
  for (name, b) in c.env do
    if let some held := b.loan then
      unless loan.compatible held do
        if let .returned _ := b then
          throw s!"range still belongs to the uncommitted accumulation epoch of {name}"
        let action := match b with | .window .. => "close" | _ => "wait"
        throw s!"range [{loan.view.first},{loan.view.stop}) conflicts with {name}. Use '{action} {name}' first"

private def Context.view (c : Context) (v : String) : Except String Slice := do
  let some (.view x) := c.env.lookup v | throw s!"expected a live region or slice, got {v}"
  return x

private def Context.window (c : Context) (v : String) (right : Right) :
    Except String (Nat × Window) := do
  let some (.window id w) := c.env.lookup v | throw s!"expected an open window, got {v}"
  unless w.right == right do throw s!"incorrect access right for window {v}"
  return (id, w)

private def Context.define (c : Context) (name : String) (b : Binding) : Except String Context := do
  c.fresh name
  return { c.set name b with next := c.next + 1 }

private def partition (c : Context) : List String → Except String Context
  | [a, ",", b, "=", "split", src, "at", k] => do
    let v ← c.view src
    c.available ⟨v, .write⟩
    let n ← Parser.number k v.count
    unless 0 < n && n < v.count do throw "split must create two nonempty views"
    c.fresh a
    let c := (c.set src .consumed).set a (.view { v with count := n })
    c.fresh b
    return c.set b (.view { v with first := v.first + n, count := v.count - n })
  | [dest, "=", "merge", a, ",", b] => do
    let x ← c.view a
    let y ← c.view b
    unless x.region == y.region && x.stop == y.first do
      throw "merge requires adjacent ordered slices of the same allocation"
    let v := { x with count := x.count + y.count }
    c.available ⟨v, .write⟩
    c.fresh dest
    return ((c.set a .consumed).set b .consumed).set dest (.view v)
  | _ => .error "malformed split or merge"

/-- The first additive borrow issues an identity. Further contributors on
    this allocation join that epoch until the last handle closes. -/
private def Context.epoch (c : Context) (region : Nat) : Nat :=
  (c.env.findSome? fun (_, b) => match b with
    | .window _ w => if w.view.region == region then w.right.group? else none
    | _ => none).getD c.next

private def Context.close (c : Context) (win : String) : Except String (Context × Op) := do
  let some (.window id w) := c.env.lookup win | throw s!"expected an open window, got {win}"
  let c ← c.event .complete
  let c := c.set win .consumed
  let some group := w.right.group? | return (c, .memory (.close id true))
  if c.env.any (fun (_, b) => match b with
      | .window _ other => other.right.group? == some group
      | _ => false) then
    return (c.set win (.returned w), .memory (.close id false))
  let env := c.env.map fun (name, b) => match b with
    | .returned prior =>
      (name, if prior.right.group? == some group then Binding.consumed else b)
    | _ => (name, b)
  return ({ c with env }, .memory (.close id true))

private def windowSpec (c : Context) (layout : Layout) (v : Slice) (access : String)
    (args : List String) : Except String Window := do
  let right : Right ← match access with
    | "read" => pure .read
    | "write" => pure .write
    | "add" => pure (.accumulate (c.epoch v.region))
    | _ => throw "expected read, write or add"
  let mut view := v
  let mut args := args
  if let "from" :: start :: "count" :: length :: rest := args then
    let i ← Parser.number start v.count
    let n ← Parser.number length v.count
    unless n > 0 && i + n ≤ v.count do throw "window outside borrowed range"
    view := { v with first := v.first + i, count := n }
    args := rest
  let "on" :: who :: rest := args | throw "expected 'on PID' after window range"
  let user ← target layout who
  let route ← match rest with
    | [] => pure Route.auto
    | ["via", "local"] => pure Route.localOnly
    | ["via", "messages"] => pure Route.messages
    | ["via", "rma"] => pure Route.rma
    | ["via", "shared"] => pure Route.shared
    | _ => throw "expected via local, shared, rma or messages"
  let w : Window := ⟨view, user, right, route⟩
  w.checkMode
  return w

private def checkMemory (p : Parser.Source) (c : Context) (words : List String) :
    Except String (Context × Op) := do
  match words with
  | [v, "=", alloc, "i64", count, "across", "all"] =>
    unless alloc == "alloc" || alloc == "alloc.shared" do throw s!"unknown allocator {alloc}"
    let n ← Parser.number count (2^60-1)
    if n == 0 then throw "empty allocation"
    let view := Slice.mk c.next n 0 n (alloc == "alloc.shared")
    return (← c.define v (.view view), .memory (.alloc view))
  | [v, "=", "launch", fn, "(", "i64", x, ")", "write", dst] =>
    let some k := p.workers.findIdx? (·.1 == fn) | throw s!"unknown worker {fn}"
    let arg ← if x == "%index" then pure none else do pure (some (← Parser.literal x))
    let view ← c.view dst
    c.available ⟨view, .write⟩
    return (← c.issue v (.task view), .memory (.launch c.next view k arg))
  | v :: "=" :: "borrow.window" :: access :: src :: rest =>
    let w ← windowSpec c p.system (← c.view src) access rest
    c.available ⟨w.view, w.right⟩
    let c ← c.event .start
    return (← c.define v (.window c.next w), .memory (.borrow c.next w))
  | [v, "=", "window.sum", "i64", win] =>
    let (id, w) ← c.window win .read
    return (← c.define v (.field c.next w.user .owned), .memory (.sum id c.next))
  | ["window.put", "i64", value, "to", win] =>
    let (id, _) ← c.window win .write
    return (c, .memory (.put id (← Parser.literal value)))
  | ["window.add", "i64", value, "to", win] =>
    let some (.window id w) := c.env.lookup win | throw s!"expected an open window, got {win}"
    unless w.right.group?.isSome do throw s!"expected an additive window, got {win}"
    return (c, .memory (.add id w.user (← argument c w.user value)))
  | ["close", win] => c.close win
  | _ => throw "unsupported or malformed process instruction"

private def checkOp (p : Parser.Source) (c : Context) (words : List String) :
    Except String (Context × Op) := do
  match words with
  | [v, "=", "spawn", fn, "(", "i64", x, ")", "on", place] =>
    let some worker := p.workers.findIdx? (·.1 == fn) | throw s!"unknown worker {fn}"
    let t ← target p.system place
    let a ← argument c t x
    return (← c.issue v (.group t), .spawn c.next worker a t)
  | [v, "=", "wait", group] => c.wait group (some v)
  | ["wait", group] => c.wait group none
  | v :: "=" :: "iexchange" :: "i64" :: src :: "to" :: dir :: more =>
    if let .flat := p.system then throw "ring exchange needs a ring topology"
    let (id, t, _) ← c.field src
    unless t == .all do throw "exchange requires one value per logical node"
    let dir ← match dir with
      | "next" => pure Direction.next
      | "prev" => pure Direction.prev
      | _ => throw "expected 'next' or 'prev'"
    unless more == [] || more == ["via", "host"] do throw "v0.1.0 supports CPU exchange only"
    let c ← c.access src .borrowRead
    return (← c.issue v (.request src), .exchange c.next id dir)
  | [v, "=", "reduce.add", "i64", src] =>
    c.fresh v
    let (id, t, _) ← c.field src
    unless t == .all do throw "reduce requires one value per logical node"
    let ctx := c.set v (.field c.next (.one 0) .owned)
    return ({ ctx with next := c.next + 1 }, .reduce c.next id)
  | ["print", "i64", field] =>
    let (id, _, _) ← c.field field
    return (c, .print id)
  | ["release", field] =>
    if let some (.view view) := c.env.lookup field then
      unless view.first == 0 && view.count == view.total do
        throw "merge the complete allocation before releasing it"
      c.available ⟨view, .write⟩
      return (c.set field .consumed, .memory (.free view.region))
    let (id, _, _) ← c.field field
    return (← c.access field .release, .release id)
  | _ => checkMemory p c words

def verify (source : Parser.Source) : Except String CheckedProgram := do
  let mut c ← Context.event {} .init
  let mut code := #[]
  for line in source.boot do
    if line.words.contains "split" || line.words.contains "merge" then
      c ← line.check (partition c line.words)
    else
      let (ctx, op) ← line.check (checkOp source c line.words)
      code := code.push op
      c := ctx
  c ← c.event .drain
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
  Program.check ⟨source.system, source.workers.map Prod.snd, code⟩

end Verify

def compile (source : String) : Except String CheckedProgram :=
  Parser.parse source >>= Verify.verify

end LLVOS
