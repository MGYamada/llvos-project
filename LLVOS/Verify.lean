module

public import LLVOS.Source
public import LLVOS.Checked
public import Std.Data.TreeMap.Lemmas

@[expose] public section

/-! The executable verifier and the transitions used by the ownership
    proofs. `step` includes name resolution. A standalone `execute` applies
    an already resolved instruction. Use `compile` or `verify` for admission. -/

namespace LLVOS

namespace Verify

inductive Binding where
  | field (id : Nat) (target : Target) (access : Access)
  | inputRead (id : Nat) (view : Slice) (job : String)
  | pending (id : Nat) (token : Completion) (destination : Access)
  | view (range : Slice)
  | window (id : Nat) (w : Window)
  | returned (id : Nat) (w : Window) -- closed handle, contribution pending epoch commit
  | consumed

def Binding.loan : Binding → Option Loan
  | .pending _ (.task v) _ => some ⟨v, .write⟩
  | .inputRead _ v _ => some ⟨v, .read⟩
  | .window _ w | .returned _ w => some ⟨w.view, w.right⟩
  | _ => none

/-- Keep all names for SSA, but scan only the outstanding range loans on
    each reservation. A timestamp preserves newest-first diagnostic order. -/
structure Environment where
  table : Std.TreeMap String (Nat × Binding) := {}
  clock : Nat := 0
  loans : List (String × Binding) := []
  covers : ∀ {k i b}, table[k]? = some (i, b) → b.loan.isSome → (k, b) ∈ loans := by simp
  agrees : ∀ {k b}, (k, b) ∈ loans → table[k]?.map Prod.snd = some b ∧ b.loan.isSome := by simp
  distinct : (loans.map Prod.fst).Nodup := by simp

def Environment.active (e : Environment) : List String := e.loans.map Prod.fst

def Environment.lookup (e : Environment) (k : String) : Option Binding :=
  e.table[k]?.map Prod.snd

def Environment.entries (e : Environment) : List (String × Binding) :=
  (e.table.toList.mergeSort fun x y => x.2.1 >= y.2.1).map fun (k, _, b) => (k, b)

/-- A fresh SSA name cannot shadow an active loan. Replacing an existing
    name removes exactly its old entry, without any lookups during scans. -/
def Environment.without (e : Environment) (k : String) : List (String × Binding) :=
  if ((e.lookup k).bind Binding.loan).isSome then e.loans.eraseP (fun p => k == p.1) else e.loans

theorem Environment.keys_without (e : Environment) (k : String) :
    (e.without k).map Prod.fst = e.active.erase k := by
  unfold without active
  split
  · rw [List.erase_eq_eraseP]
    generalize e.loans = xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.eraseP_cons]
      split <;> simp [ih]
  next absent =>
    symm
    apply List.erase_of_not_mem
    intro mem
    obtain ⟨⟨a,b⟩, h, rfl⟩ := List.mem_map.mp mem
    obtain ⟨found, loan⟩ := e.agrees h
    simp [lookup, found, loan] at absent

theorem Environment.mem_without (e : Environment) (k a : String) (v : Binding) :
    (a, v) ∈ e.without k ↔ a ≠ k ∧ (a, v) ∈ e.loans := by
  by_cases eq : a = k
  · subst a
    have no : k ∉ (e.without k).map Prod.fst := by
      rw [keys_without]
      exact e.distinct.not_mem_erase
    exact iff_of_false (fun h => no (List.mem_map_of_mem h)) (by simp)
  · simp only [eq, ne_eq, not_false_eq_true, true_and, without]
    split
    · exact List.mem_eraseP_of_neg (by simp [Ne.symm eq])
    · rfl

def Environment.set (e : Environment) (k : String) (b : Binding) : Environment where
  table := e.table.insert k (e.clock, b)
  clock := e.clock + 1
  loans := if b.loan.isSome then (k, b) :: e.without k else e.without k
  covers := by
    intro a i v found loan
    simp only [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq] at found
    split at found
    next same => cases found; simp [loan, same]
    next ne =>
      have mem := (e.mem_without k a v).mpr ⟨Ne.symm ne, e.covers found loan⟩
      split <;> simp [mem]
  agrees := by
    intro a v mem
    simp only [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]
    by_cases h : k = a
    · subst a
      split at mem <;> simp [mem_without] at mem
      simp_all
    · rw [ite_eq_right h]
      apply e.agrees
      split at mem <;> simp [mem_without, Ne.symm h] at mem <;> exact mem
  distinct := by
    split <;> simp only [List.map_cons, keys_without]
    · exact List.nodup_cons.mpr ⟨e.distinct.not_mem_erase, e.distinct.erase _⟩
    · exact e.distinct.erase _

theorem Environment.lookup_set (e : Environment) (k : String) (b : Binding) (a : String) :
    (e.set k b).lookup a = if a = k then some b else e.lookup a := by
  simp only [lookup, set, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]
  by_cases h : a = k
  · simp [h]
  · simp [h, Ne.symm h]

theorem Environment.active_of_loan {e : Environment} {k : String} {b : Binding}
    (h : e.lookup k = some b) (l : b.loan.isSome) : k ∈ e.active := by
  obtain ⟨⟨i, v⟩, found, rfl⟩ := Option.map_eq_some_iff.mp h
  exact List.mem_map_of_mem (e.covers found l)

/-- The next site is shared by allocations, asynchronous tickets and fields.
    Consumed names remain in scope to prevent rebinding. -/
structure Context where
  env : Environment := {}
  world : World := .cold
  next : Nat := 0
  types : Std.TreeMap Nat ScalarType := {}
  /-- Actual word counts for control-flow reads with conservative loans. -/
  readCounts : Std.TreeMap Nat Nat := {}

/-- A ticket and its result share one site even when waits occur out of
    issue order. Only floating sites need entries. -/
def Context.withType (c : Context) (ty : ScalarType) : Context :=
  { c with types := if ty.isFloat then c.types.insert c.next ty else c.types }

def Context.typeOf (c : Context) (id : Nat) : ScalarType := c.types.getD id .i64

def Context.set (c : Context) (name : String) (b : Binding) : Context :=
  { c with env := c.env.set name b }

def Context.fresh (c : Context) (v : String) : Except Diagnostic Unit := do
  -- The internal reduction temporary contains a space, which cannot
  -- occur inside a source token. Validate its user-supplied suffix too.
  Parser.name '%' (v.dropPrefix "root ").toString
  if ["%pid", "%nodes", "%rank", "%size", "%index"].contains v || (c.env.lookup v).isSome then
    throw <| diagnostic .duplicateName s!"duplicate or reserved name {v}" [v]

def Context.event (c : Context) (e : Event) : Except Diagnostic Context := do
  let some w := c.world.step e | throw <| diagnostic .resourceState s!"invalid world transition {repr e}"
  return { c with world := w }

def Context.field (c : Context) (v : String) : Except Diagnostic (Nat × Target × Access) := do
  match c.env.lookup v with
  | some (.field _ _ .released) => throw <| diagnostic .resourceState s!"use of released field {v}" [v]
  | some (.field _ _ .writer) => throw <| diagnostic .resourceState s!"field {v} has an exclusive borrow" [v]
  | some (.field id target access) => return (id, target, access)
  | some (.pending _ token _) =>
    let hint := match token with
      | .task _ => s!"Use 'wait {v}' to return the loan. A memory task produces no field"
      | _ => s!"Use '%value = wait {v}' and pass the resulting field"
    throw <| diagnostic .invalidReference s!"expected a live field, but {v} is a pending ticket" [v]
      (some hint)
  | _ => throw <| diagnostic .invalidReference s!"expected a live field, got {v}" [v]

def reductionName (maximum : Bool) (ty : ScalarType) : String :=
  if maximum then (if ty.isFloat then "reduce.maximum" else "reduce.umax")
  else (if ty.isFloat then "reduce.fadd" else "reduce.add")

def Context.typedField (c : Context) (v : String) (ty : ScalarType) (op : Option String := none) :
    Except Diagnostic (Nat × Target) := do
  let (id, domain, _) ← c.field v
  let actual := c.typeOf id
  (Parser.requireType ty actual s!"field {v}" [v]).mapError fun d =>
    match op with
    | some name =>
      let name := if name.startsWith "reduce." then
          reductionName (["reduce.umax", "reduce.maximum"].contains name) actual else name
      { d with suggestion := some s!"Use '{name} {actual.llvm} {v}' to match the field type" }
    | none => d
  return (id, domain)

def prerequisite (code : DiagnosticCode) (message action : String)
    (names : List String) : Diagnostic :=
  let steps := names.map fun name => s!"{action} {name}"
  match steps with
  | [] => diagnostic code message
  | [step] => diagnostic code message names (some s!"Use '{step}' first") (some step)
  | _ => diagnostic code message names (some ("Use '" ++ String.intercalate "' and '" steps ++ "' first"))

def Context.borrowed (c : Context) (v : String) (message : String) : Diagnostic :=
  let requests := c.env.entries.filterMap fun (name, b) => match b with
    | .pending _ (.request src) _ => if src == v then some name else none
    | _ => none
  prerequisite .loanConflict message "wait" requests

def Context.access (c : Context) (v : String) (action : Action) : Except Diagnostic Context := do
  let (id, t, a) ← c.field v
  let some a' := a.step action | throw <| c.borrowed v s!"field {v} is still borrowed"
  return c.set v (.field id t a')

def Context.issue (c : Context) (v : String) (token : Completion) : Except Diagnostic Context := do
  c.fresh v
  let c ← c.event .start
  let some dst := Access.owned.step .borrowWrite |
    throw <| diagnostic .resourceState "cannot reserve destination"
  let c := c.set v (.pending c.next token dst)
  return { c with next := c.next + 1 }

def Context.publish (c : Context) (id : Nat) (members : Target) (ready : Access)
    (dest : Option String) : Except Diagnostic (Context × Op) := do
  let mut c := c
  if let some result := dest then
    c.fresh result
    c := c.set result (.field id members ready)
  return (c, .wait id members (dest.map fun _ => id))

def Context.unknownTicket (c : Context) (v : String) : Diagnostic :=
  let pending := c.env.entries.filterMap fun (name, b) => match b with
    | .pending .. => some name
    | _ => none
  let hint := match pending with
    | [] => "Start an operation before waiting for it"
    | [name] => s!"Check the ticket name. Only {name} is pending"
    | names => "Check the ticket name against " ++ String.intercalate ", " names
  diagnostic .unknownTicket s!"no pending operation {v}" [v] (some hint)

def Context.wait (c : Context) (v : String) (dest : Option String) :
    Except Diagnostic (Context × Op) := do
  let some (.pending id token dst) := c.env.lookup v | throw (c.unknownTicket v)
  let some ready := dst.step .endWrite | throw <| diagnostic .resourceState "invalid pending destination" [v]
  let mut c ← c.event .complete
  c := c.set v .consumed
  if let .task _ := token then
    if dest.isSome then
      throw <| diagnostic .invalidArgument
        "a memory task returns its loan without a result field" [v] (some s!"Use 'wait {v}'")
    return (c, .memory (.awaitTask id))
  if let .request source := token then c ← c.access source .endRead
  c.publish id (match token with | .group t => t | _ => Target.all) ready dest

def target (layout : Layout) (s : String) : Except Diagnostic Target := do
  if s == "all" then return .all
  let pid ← Parser.number s 2147483646
  if let .ring (.fixed m) := layout then
    if pid ≥ m then throw <| diagnostic .invalidTarget s!"logical process {pid} outside ring of size {m}"
  if let .grid rows cols .. := layout then
    if pid ≥ rows * cols then
      throw <| diagnostic .invalidTarget s!"logical process {pid} outside grid of size {rows * cols}"
  return .one pid

def argument (c : Context) (t : Target) (s participant : String) (ty : ScalarType) :
    Except Diagnostic Arg := do
  let systemValue := fun a => do
    Parser.requireType ty .i64 s [s]
    pure a
  match s with
  | "%pid" => systemValue .pid
  | "%nodes" => systemValue .nodes
  | "%rank" => systemValue .rank
  | "%size" => systemValue .size
  | _ =>
    if s.startsWith "%" then
      let (id, domain) ← c.typedField s ty
      unless domain == .all || domain == t do
        let required := match t with | .all => "all PIDs" | .one i => s!"PID {i}"
        throw <| diagnostic .targetMismatch s!"field {s} does not cover {participant}" [s]
          (some s!"Use a field covering {required} or a literal")
      return .field id
    return .lit (← Parser.typedLiteral ty s)

def conflicts (loan : Loan) (entry : String × Binding) : Bool :=
  entry.2.loan.any fun held => !loan.compatible held

def openInGroup (group : Nat) (entry : String × Binding) : Bool :=
  match entry.2 with
  | .window _ other => other.right.group? == some group
  | _ => false

def kernelKey (i : Nat) (job : String) := s!"kernel {i} {job}"

def visibleJob (job : String) := (job.splitOn " ").getLast?.getD job

def Context.uncommitted (c : Context) (w : Window) (message : String) : Diagnostic :=
  let handles := w.right.group?.toList.flatMap fun group =>
    (c.env.loans.filter (openInGroup group)).map Prod.fst
  if w.route == .kernel then
    prerequisite .uncommittedEpoch message "wait" (handles.map visibleJob).eraseDups
  else prerequisite .uncommittedEpoch message "close" handles

def Context.available (c : Context) (loan : Loan) : Except Diagnostic Unit := do
  let some (name, b) := c.env.loans.find? (conflicts loan) | return ()
  let range := s!"range [{loan.view.first},{loan.view.stop})"
  if let .returned _ w := b then
    throw <| c.uncommitted w s!"{range} still belongs to an uncommitted accumulation epoch"
  let name := match b with | .inputRead _ _ job => job | _ => visibleJob name
  let action := match b with | .window _ w => if w.route == .kernel then "wait" else "close" | _ => "wait"
  throw <| prerequisite .loanConflict s!"{range} conflicts with {name}" action [name]

def Context.view (c : Context) (v : String) : Except Diagnostic Slice := do
  let some (.view x) := c.env.lookup v |
    throw <| diagnostic .invalidReference s!"expected a live region or slice, got {v}" [v]
  return x

def rightName : Right → String
  | .read => "read"
  | .write => "write"
  | .accumulate _ => "add"

def wrongRight (v : String) (actual : Right) (needed : String) : Diagnostic :=
  diagnostic .windowRight s!"window {v} has '{rightName actual}' access" [v]
    (some s!"Use 'borrow.window {needed}' to grant the required right")

def Context.window (c : Context) (v : String) (right : Right) :
    Except Diagnostic (Nat × Window) := do
  let some (.window id w) := c.env.lookup v |
    throw <| diagnostic .invalidReference s!"expected an open window, got {v}" [v]
  unless w.right == right do throw <| wrongRight v w.right (rightName right)
  return (id, w)

def Context.define (c : Context) (name : String) (b : Binding) : Except Diagnostic Context := do
  c.fresh name
  return { c.set name b with next := c.next + 1 }

/-- The first additive borrow issues an identity. Further contributors on
    this allocation join that epoch until the last handle closes. -/
def Context.epoch (c : Context) (region : Nat) (kernel := false) : Nat :=
  (c.env.loans.findSome? fun (_, b) => match b with
    | .window _ w => if w.view.region == region && (w.route == .kernel) == kernel then w.right.group? else none
    | _ => none).getD c.next

def Binding.settle (group : Nat) : Binding → Binding
  | .returned id w =>
    if w.right.group? == some group then .consumed else .returned id w
  | b => b

def Environment.commit (e : Environment) (group : Nat) (name : String) : Environment :=
  match e.lookup name with
  | some (.returned _ w) =>
    if w.right.group? == some group then e.set name .consumed else e
  | _ => e

def Context.settle (c : Context) (group : Nat) : Context :=
  { c with env := c.env.active.foldl (fun e k => e.commit group k) c.env }

def Context.close (c : Context) (win : String) : Except Diagnostic (Context × Op) := do
  let some (.window id w) := c.env.lookup win |
    throw <| diagnostic .invalidReference s!"expected an open window, got {win}" [win]
  let c ← c.event .complete
  let c := c.set win .consumed
  let some group := w.right.group? | return (c, .memory (.close id true))
  if c.env.loans.any (openInGroup group) then
    return (c.set win (.returned id w), .memory (.close id false))
  return (c.settle group, .memory (.close id true))

/-- A slice relative to a particular named owner, in i64 words. -/
def Within (child parent : Slice) : Prop :=
  child.region = parent.region ∧ child.total = parent.total ∧ child.shared = parent.shared ∧
  parent.first ≤ child.first ∧ child.stop ≤ parent.stop ∧ 0 < child.count

structure Selection (parent : Slice) where
  window : Window
  within : Within window.view parent

def subrange? (v : Slice) (offset count : Nat) : Option { x : Slice // Within x v } :=
  if h : 0 < count ∧ count ≤ v.count ∧ offset ≤ v.count - count then
    some ⟨{ v with first := v.first + offset, count }, by
      refine ⟨rfl, rfl, rfl, Nat.le_add_right _ _, ?_, h.1⟩
      change v.first + offset + count ≤ v.first + v.count
      omega⟩
  else none

def selectRange (v : Slice) (args : List String) :
    Except Diagnostic ({ x : Slice // Within x v } × List String) := do
  if let "from" :: start :: "count" :: length :: rest := args then
    let i ← Parser.number start (2^60-1)
    let n ← Parser.number length (2^60-1)
    if let some selected := subrange? v i n then return (selected, rest)
    throw <| diagnostic .invalidRange "window outside borrowed range"
  if h : 0 < v.count then
    return (⟨v, by simp [Within, h]⟩, args)
  throw <| diagnostic .invalidRange "empty window"

def windowSpec (c : Context) (layout : Layout) (v : Slice) (access : String)
    (args : List String) : Except Diagnostic (Selection v) := do
  let right : Right ← match access with
    | "read" => pure .read
    | "write" => pure .write
    | "add" => pure (.accumulate (c.epoch v.region))
    | _ => throw <| diagnostic .windowRight "expected read, write or add"
  let (range, rest) ← selectRange v args
  let "on" :: who :: rest := rest |
    throw <| diagnostic .malformedInstruction "expected '[from OFFSET count LENGTH] on PID' after window source"
  let user ← target layout who
  let route ← match rest with
    | [] => pure Route.auto
    | ["via", "local"] => pure Route.localOnly
    | ["via", "messages"] => pure Route.messages
    | ["via", "rma"] => pure Route.rma
    | ["via", "shared"] => pure Route.shared
    | _ => throw <| diagnostic .windowMode "expected via local, shared, rma or messages"
  if v.ty.isFloat && right == .write then
    throw <| diagnostic .typeMismatch "floating windows require read or add access" []
      (some s!"Use 'window.load {v.ty}' on a read window, 'window.add {v.ty}' on an additive window, or 'launch' to overwrite")
  let w : Window := ⟨range.val, user, right, route⟩
  w.checkMode.mapError (diagnostic .windowMode ·)
  return ⟨w, range.property⟩

/-- One source instruction. Partition changes have no numeric opcode.
    Resolve expressions before changing the environment. -/
inductive Instruction where
  | split (left right src cut : String)
  | merge (dst left right : String)
  | alloc (dst : String) (n : Nat) (shared : Bool) (element : Option ScalarType)
  | startRead (job src : String)
  | stencil (job dst : String) (worker : Stencil)
  | finishRead (job : String)
  | launch (job src : String) (worker : Stencil) (value : Option UInt64)
  | borrow (dst src access : String) (args : List String)
  | close (name : String)
  | release (name : String)
  | spawn (job : String) (worker : Nat) (arg : Arg) (t : Target) (output : ScalarType)
  | exchange (job src : String) (field : Nat) (dir : Direction)
  | wait (job : String) (dest : Option String)
  | fieldAdd (dest : String) (left right : Nat)
  | reduce (dest : String) (field : Nat)
  | broadcast (dest : String) (field : Nat) (ty : ScalarType)
  | fpField (dest : String) (left right : Nat) (ty : ScalarType) (op : FieldOp)
  | fpReduce (dest : String) (field : Nat) (ty : ScalarType)
  | reduceMax (dest : String) (field : Nat) (ty : ScalarType)
  | print (field : Nat)
  | sum (dest : String) (handle : Nat) (user : Target) (ty : ScalarType)
  | windowMax (dest : String) (handle : Nat) (user : Target) (ty : ScalarType)
  | shardSum (dest src : String)
  | shardFill (dst : String) (field : Nat)
  | put (handle : Nat) (value : UInt64)
  | add (handle : Nat) (users : Target) (arg : Arg)

def forms : String → List String
  | "split" => ["%left, %right = split %region at COUNT"]
  | "merge" => ["%region = merge %left, %right"]
  | "alloc" => ["%region = alloc TYPE COUNT across all"]
  | "alloc.shared" => ["%region = alloc.shared TYPE COUNT across all"]
  | "launch" => ["%job = launch @kernel(%input, %output, %coefficient)"]
  | "borrow.window" => ["%w = borrow.window RIGHT %region [from OFFSET count LENGTH] on PID [via ROUTE]"]
  | "shard.sum" => ["%v = shard.sum i64 %region"]
  | "shard.fill" => ["shard.fill i64 %field to %region"]
  | "window.load" => ["%v = window.load TYPE %w"]
  | "window.put" => ["window.put i64 LITERAL to %w"]
  | "window.add" => ["window.add TYPE ARG to %w"]
  | "close" => ["close %w"]
  | "spawn" => ["%g = spawn @worker(i64 ARG) on PID_OR_ALL", "%g = spawn @worker(float ARG) on PID_OR_ALL",
      "%g = spawn @worker(double ARG) on PID_OR_ALL"]
  | "wait" => ["wait %ticket", "%v = wait %ticket"]
  | "iexchange" =>
    ["%t = iexchange TYPE %v to DIRECTION [via host]",
     "%n, %s, %w, %e = iexchange TYPE %v to neighbors [via host]"]
  | "field.add" => ["%v = field.add TYPE %left, %right"]
  | "field.mul" => ["%v = field.mul float %left, %right", "%v = field.mul double %left, %right"]
  | "reduce.add" | "reduce.fadd" | "reduce.umax" | "reduce.maximum" =>
    ["%field = reduce.OP TYPE %source", "%field, %scalar = reduce.OP TYPE %source on all"]
  | "print" => ["print i64 %field", "print float %field", "print double %field"]
  | "release" => ["release %name"]
  | "ret" => ["ret void"]
  | _ => []

def malformed (words : List String) : Diagnostic :=
  let head := words.headD ""
  let rhs := match words.dropWhile (· != "=") with
    | _ :: word :: _ => word
    | _ => head
  let op := if (forms head).isEmpty then rhs else head
  let expected := forms op
  if expected.isEmpty then
    diagnostic .unknownInstruction s!"unknown process instruction '{op}'"
  else
    diagnostic .malformedInstruction s!"malformed '{op}' instruction" []
      (some ("Expected '" ++ String.intercalate "' or '" expected ++ "'"))

def literalArg (value expected : String) : Except Diagnostic UInt64 :=
  (Parser.literal value).mapError fun d =>
    if value.startsWith "%" then diagnostic .invalidArgument s!"invalid argument '{value}'" [value] (some expected)
    else { d with suggestion := some expected }

def findWorker (p : Parser.Source) (fn : String) : Except Diagnostic (Nat × Worker) := do
  let some k := p.workers.findFinIdx? (·.1 == fn) |
    throw <| diagnostic .unknownWorker s!"unknown worker {fn}" [fn]
  return (k.val, p.workers[k].2)

def memoryType (op ty : String) : Except Diagnostic Unit := do
  unless ty == "i64" do
    let hint := if op == "shard.sum" && ["f32", "f64"].contains ty then
        s!"Borrow a read window %w on the region and use 'reduce.fadd {SSA.Text.numericToken ty} %w'"
      else "Use i64 for this operation. Read a single floating word with 'window.load'"
    throw <| diagnostic .typeMismatch s!"{op} requires i64, got {ty}" [] (some hint)

def memoryWorker (p : Parser.Source) (c : Context) (fn ty dst : String) (index : Bool)
    (input : Option String := none) : Except Diagnostic (Nat × ScalarType) := do
  let (k, w) ← findWorker p fn
  unless w.extra.isEmpty do throw <| diagnostic .typeMismatch s!"wrong number of launch arguments for {fn}"
  let arg ← Parser.scalarType ty
  let out ← c.view dst
  let expected := out.ty
  let hint := match input with
    | some src => s!"Use 'launch @kernel({src}, {dst})' with matching {expected.llvm} slices"
    | none => s!"Declare the output slice as 'write {expected.llvm}' and store a matching value"
  unless w.input == arg && w.output == expected && (arg == expected || (index && arg == .i64)) do
    throw <| diagnostic .typeMismatch
      s!"{fn} takes {w.input.llvm} and returns {w.output.llvm}, launch supplies {arg.llvm} and writes {expected.llvm}" [dst] (some hint)
  if let some src := input then
    let region ← c.view src
    unless region.ty == expected do
      throw <| diagnostic .typeMismatch s!"neighbors reads {region.ty} and writes {expected}" [src, dst]
        (some s!"Allocate {src} with 'alloc {expected.llvm} COUNT across all'")
  return (k, arg)

def integerRegion (c : Context) (src : String) : Except Diagnostic Unit := do
  let region ← c.view src
  if region.ty.isFloat then
    throw <| diagnostic .typeMismatch s!"expected an i64 region, got {region.ty}" [src]
      (some s!"Use 'window.load {region.ty.llvm} %w' on a one-word read window or allocate i64 storage")

def bulk (p : Parser.Source) (c : Context) (b : Parser.Bulk) : Except Diagnostic Instruction := do
  let (k, w) ← findWorker p b.fn
  let dst ← c.view b.dst
  unless w.params.size == b.args.size do
    throw <| diagnostic .typeMismatch s!"{b.fn} expects {w.params.size} launch arguments, got {b.args.size}" [b.fn]
  Parser.requireType w.output dst.ty b.dst [b.dst]
  let mut args := #[]
  let mut halo := none
  for a in b.args, ty in w.params do
    let t ← Parser.scalarType a.ty
    Parser.requireType ty t b.fn [b.fn]
    let arg ← match a.kind with
      | .index => pure a.kind
      | .literal _ => pure <| Element.literal (← Parser.typedLiteral t a.value)
      | .uniform _ => pure a.kind
      | .output => do
        Parser.requireType t dst.ty b.dst [b.dst]
        pure a.kind
      | .neighbors | .left | .right | .element => do
        let src ← c.view a.value
        Parser.requireType t src.ty a.value [a.value]
        unless dst.total == src.total do
          throw <| diagnostic .invalidRange "bulk inputs and output need equal lengths" [a.value, b.dst]
        if a.kind.halo then
          Parser.requireType t dst.ty b.dst [b.dst]
          if let some old := halo then
            if old != a.value then
              throw <| diagnostic .invalidArgument "left, right and neighbors must share one input region" [old, a.value]
          halo := some a.value
        pure a.kind
    args := args.push arg
  -- An old word at the same index is covered by the exclusive output loan.
  if Stencil.readCount args == 0 then
    return .launch b.job b.dst ⟨k, args⟩ none
  -- Preserve the encoding of the original two-read launch.
  let saved := if w.legacyPair && args == #[.neighbors, .element] then #[] else args
  return .stencil b.job b.dst ⟨k, saved⟩

def resolve (p : Parser.Source) (c : Context) (words : List String) :
    Except Diagnostic Instruction := do
  match words with
  | [a, ",", b, "=", "split", src, "at", k] => return .split a b src k
  | [dest, "=", "merge", a, ",", b] => return .merge dest a b
  | [v, "=", alloc, ty, count, "across", "all"] =>
    unless alloc == "alloc" || alloc == "alloc.shared" do throw (malformed words)
    let element ← Parser.scalarType ty
    return .alloc v (← Parser.number count (2^60-1)) (alloc == "alloc.shared")
      (if element.isFloat then some element else none)
  | ["stencil input", job, src] => return .startRead job src
  | ["stencil return", job] => return .finishRead job
  | [job, "=", "launch", fn, "(", ty, "neighbors", src, ")", "write", dst] =>
    let v ← c.view src
    unless v.ty.isFloat || 2 ≤ v.count do
      throw <| diagnostic .invalidRange "neighbors requires at least two words" [src]
    return .stencil job dst ⟨(← memoryWorker p c fn ty dst false (some src)).1, #[]⟩
  | [v, "=", "launch", fn, "(", ty, x, ")", "write", dst] =>
    if x == dst then return ← bulk p c ⟨v, fn, #[⟨ty, .output, x⟩], dst⟩
    let (k, argTy) ← memoryWorker p c fn ty dst (x == "%index")
    if (c.view x).toOption.isSome then
      throw <| diagnostic .invalidArgument s!"{x} is a region, not a scalar input" [x]
        (some s!"Use '{ty} neighbors {x}' for the neighbor sum or '{ty} element {x}' for its own element")
    let arg ← if x == "%index" then pure none
      else if argTy.isFloat then some <$> Parser.typedLiteral argTy x
      else some <$> literalArg x "launch takes a literal or %index, or use neighbors %input for a stencil"
    return .launch v dst ⟨k, #[]⟩ arg
  | _ :: "=" :: "launch" :: _ =>
    let some b := Parser.bulk? words | throw (malformed words)
    bulk p c b
  | v :: "=" :: "borrow.window" :: access :: src :: rest =>
    return .borrow v src access rest
  | [v, "=", "shard.sum", ty, src] =>
    memoryType "shard.sum" ty
    integerRegion c src
    return .shardSum v src
  | ["shard.fill", ty, src, "to", dst] =>
    memoryType "shard.fill" ty
    let (id, t) ← c.typedField src .i64
    unless t == .all do
      throw <| diagnostic .targetMismatch "shard.fill requires one value per logical node" [src]
    integerRegion c dst
    return .shardFill dst id
  | [v, "=", "window.load", ty, win] =>
    let (id, w) ← c.window win .read
    let actual := w.view.ty
    let count := c.readCounts.getD id w.view.count
    unless (← Parser.scalarType ty) == actual do
      throw <| diagnostic .typeMismatch s!"incompatible read of {actual.llvm} window {win}" [win]
        (some (if count == 1 then s!"Use 'window.load {actual.llvm} {win}' for a single word"
          else s!"Use '{reductionName false actual} {actual.llvm} {win}' to sum the read window"))
    if count != 1 then
      throw <| diagnostic .invalidRange "window.load requires one word" [win]
        (some "Borrow a range with 'from OFFSET count 1'")
    return .sum v id w.user actual
  | ["window.put", ty, value, "to", win] =>
    memoryType "window.put" ty
    let (id, _) ← c.window win .write
    return .put id (← literalArg value "window.put takes a literal")
  | ["window.add", ty, value, "to", win] =>
    let some (.window id w) := c.env.lookup win |
      throw <| diagnostic .invalidReference s!"expected an open window, got {win}" [win]
    unless w.right.group?.isSome do throw <| wrongRight win w.right "add"
    Parser.requireType w.view.ty (← Parser.scalarType ty) win [win]
    return .add id w.user (← argument c w.user value "window borrower" w.view.ty)
  | ["close", win] => return .close win
  | [v, "=", "spawn", fn, "(", ty, x, ")", "on", place] =>
    let (worker, w) ← findWorker p fn
    unless w.extra.isEmpty do throw <| diagnostic .typeMismatch s!"{fn} needs a multi-input bulk launch"
    let ty ← Parser.scalarType ty
    Parser.requireType w.input ty s!"argument of {fn}" [fn]
    let t ← target p.system place
    return .spawn v worker (← argument c t x "spawn target" ty) t w.output
  | [v, "=", "wait", group] => return .wait group (some v)
  | ["wait", group] => return .wait group none
  | v :: "=" :: "iexchange" :: ty :: src :: "to" :: dir :: more =>
    if let .flat := p.system then throw <| diagnostic .invalidTarget "exchange needs a ring or grid topology"
    let (id, t) ← c.typedField src (← Parser.scalarType ty) (some "iexchange")
    unless t == .all do
      throw <| diagnostic .targetMismatch "exchange requires one value per logical node" [src]
    let dir ← match dir with
      | "next" => pure Direction.next
      | "prev" => pure Direction.prev
      | "north" => pure Direction.north
      | "south" => pure Direction.south
      | "west" => pure Direction.west
      | "east" => pure Direction.east
      | _ => throw <| diagnostic .invalidTarget "unknown exchange direction"
    unless p.system.directions.contains dir do
      throw <| diagnostic .invalidTarget "direction outside system topology"
    unless more == [] || more == ["via", "host"] do
      throw <| diagnostic .invalidTarget "LLVOS supports CPU exchange only"
    return .exchange v src id dir
  | [v, "=", op, ty, a, ",", b] =>
    unless op == "field.add" || op == "field.mul" do throw (malformed words)
    let ty ← Parser.scalarType ty
    if op == "field.mul" && !ty.isFloat then
      throw <| diagnostic .typeMismatch s!"field.mul requires float or double, got {ty}" []
        (some "Convert both fields to the same floating type with 'uitofp' in a worker")
    let (left, ta) ← c.typedField a ty
    let (right, tb) ← c.typedField b ty
    unless ta == .all && tb == .all do
      throw <| diagnostic .targetMismatch s!"{op} requires two full fields" [a, b]
        (some "Provide one value per logical PID on each side")
    if ty.isFloat then return .fpField v left right ty (if op == "field.add" then .add else .mul)
    return .fieldAdd v left right
  | ["broadcast root", v, root, _, _] =>
    let (id, _, _) ← c.field root
    return .broadcast v id (c.typeOf id)
  | [v, "=", "reduce.add", ty, src] | [v, "=", "reduce.fadd", ty, src]
  | [v, "=", "reduce.umax", ty, src] | [v, "=", "reduce.maximum", ty, src] =>
    let ty ← Parser.scalarType ty
    let maximum := words[2]?.any (["reduce.umax", "reduce.maximum"].contains ·)
    if c.env.lookup src matches some (.window ..) then
      let (id, w) ← c.window src .read
      (Parser.requireType w.view.ty ty src [src]).mapError fun d =>
        { d with suggestion := some s!"Use '{reductionName maximum w.view.ty} {w.view.ty.llvm} {src}'" }
      if maximum then return .windowMax v id w.user ty
      return .sum v id w.user ty
    let (id, t) ← c.typedField src ty words[2]?
    unless t == .all do
      throw <| diagnostic .targetMismatch "reduce requires one value per logical node" [src]
    if maximum then return .reduceMax v id ty
    if ty.isFloat then return .fpReduce v id ty
    return .reduce v id
  | ["print", ty, field] => return .print (← c.typedField field (← Parser.scalarType ty) (some "print")).1
  | ["release", field] => return .release field
  | _ => throw (malformed words)

/-- Reserved, unspellable key for the read half of a stencil. -/
def inputKey (job : String) := "input " ++ job

/-- Apply precisely one checked source step, including erased operations. -/
def execute (layout : Layout) (c : Context) : Instruction → Except Diagnostic (Context × Option Op)
  | .split a b src k => do
    let v ← c.view src
    c.available ⟨v, .write⟩
    let n ← Parser.number k (2^60-1)
    unless 0 < n && n < v.count do
      throw <| diagnostic .invalidRange "split must create two nonempty views" [src]
    c.fresh a
    c.fresh b
    if a == b then throw <| diagnostic .duplicateName s!"duplicate or reserved name {b}" [b]
    let c := (c.set src .consumed).set a (.view { v with count := n })
    return (c.set b (.view { v with first := v.first + n, count := v.count - n }), none)
  | .merge dest a b => do
    let x ← c.view a
    let y ← c.view b
    unless x.region == y.region && x.stop == y.first do
      throw <| diagnostic .invalidRange "merge requires adjacent ordered slices of the same allocation" [a, b]
    let v := { x with count := x.count + y.count }
    c.available ⟨v, .write⟩
    c.fresh dest
    return (((c.set a .consumed).set b .consumed).set dest (.view v), none)
  | .alloc v n shared element => do
    if n == 0 then throw <| diagnostic .invalidRange "empty allocation" [v]
    let view := Slice.mk c.next n 0 n shared element
    return (← c.define v (.view view), some (.memory (.alloc view)))
  | .startRead job src => do
    let v ← c.view src
    unless v.first == 0 && v.count == v.total && 0 < v.count do
      throw <| diagnostic .invalidRange "neighbors requires a complete nonempty input" [src]
    c.available ⟨v, .read⟩
    c.fresh (visibleJob job)
    unless (c.env.lookup (inputKey job)).isNone do
      throw <| diagnostic .duplicateName s!"duplicate job {job}" [job]
    let c' := c.set (inputKey job) (.inputRead c.next v (visibleJob job))
    return ({ c' with next := c.next + 1 }, some (.memory (.startRead c.next v)))
  | .stencil job dst k => do
    let some (.inputRead id input _) := c.env.lookup (inputKey job) |
      throw <| diagnostic .resourceState "missing stencil input" [job]
    let v ← c.view dst
    unless id+1 == c.next && v.first == 0 && v.count == v.total && v.count == input.count do
      throw <| diagnostic .invalidRange "neighbors requires two complete regions of equal size" [dst]
    if input.region == v.region then
      throw <| diagnostic .invalidRange "neighbors requires distinct input and output regions" [dst]
    c.available ⟨v, .write⟩
    return (← c.issue job (.task v), some (.memory (.stencil c.next v input.region k)))
  | .finishRead job => do
    let some (.inputRead id v saved) := c.env.lookup (inputKey job) |
      throw <| diagnostic .resourceState "missing stencil input" [job]
    let some .consumed := c.env.lookup saved |
      throw <| diagnostic .resourceState "stencil input still in use" [job]
    return (c.set (inputKey job) .consumed, some (.memory (.finishRead id v.region)))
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
        throw <| diagnostic .invalidRange "merge the complete allocation before releasing it" [field]
      c.available ⟨view, .write⟩
      return (c.set field .consumed, some (.memory (.free view.region)))
    let (id, _, _) ← c.field field
    return (← c.access field .release, some (.release id))
  | .spawn v k a t ty => do
    return (← (c.withType ty).issue v (.group t), some (.spawn c.next k a t))
  | .exchange v src id dir => do
    let c ← c.access src .borrowRead
    return (← (c.withType (c.typeOf id)).issue v (.request src), some (.exchange c.next id dir))
  | .wait group dest => do
    let (c, op) ← c.wait group dest
    return (c, some op)
  | .fieldAdd v a b => do
    return (← c.define v (.field c.next .all .owned), some (.fieldAdd c.next a b))
  | .reduce v id => do
    return (← c.define v (.field c.next (.one 0) .owned), some (.reduce c.next id))
  | .fpField v a b ty op => do
    return (← (c.withType ty).define v (.field c.next .all .owned), some (.fpField c.next a b ty op))
  | .broadcast v id ty => do
    return (← (c.withType ty).define v (.field c.next .all .owned), some (.broadcast c.next id))
  | .reduceMax v id ty => do
    return (← (c.withType ty).define v (.field c.next (.one 0) .owned), some (.reduceMax c.next id ty))
  | .fpReduce v id ty => do
    return (← (c.withType ty).define v (.field c.next (.one 0) .owned), some (.fpReduce c.next id ty))
  | .print id => .ok (c, some (.print id))
  | .shardSum dst src => do
    let view ← c.view src
    c.available ⟨view, .read⟩
    return (← c.define dst (.field c.next .all .owned), some (.memory (.shardSum view c.next)))
  | .shardFill dst id => do
    let view ← c.view dst
    c.available ⟨view, .write⟩
    return (c, some (.memory (.shardFill view id)))
  | .windowMax v id t ty => do
    return (← (c.withType ty).define v (.field c.next t .owned), some (.memory (.maximum id c.next)))
  | .sum v id t ty => do
    return (← (c.withType ty).define v (.field c.next t .owned), some (.memory (.sum id c.next)))
  | .put id value => .ok (c, some (.memory (.put id value)))
  | .add id users arg => .ok (c, some (.memory (.add id users arg)))

/-- Retain resolved source instructions for diagnostics only. Unlike site IDs,
    this history includes erased splits and merges. Only successful steps enter it. -/
abbrev Located := Nat × Instruction

structure State where
  context : Context
  code : Array Op := #[]
  history : List Located := []

def State.record (s : State) (site : Located) (r : Context × Option Op) : State :=
  -- Read history first so the old state can be released before the array
  -- push. Keeping it live across the push copies the whole prefix.
  let history := site :: s.history
  let code := match r.2 with | some op => s.code.push op | none => s.code
  { context := r.1, code, history }

/-- Build the source index only on a failed shutdown. Many tickets can
    remain open, and looking for each definition separately is quadratic. -/
def State.origins (s : State) : Std.HashMap String Nat := Id.run do
  let mut lines : Std.HashMap String Nat := {}
  for (n, cmd) in s.history do
    match cmd with
    | .split a b .. => lines := (lines.insert a n).insert b n
    | .shardSum dst .. | .merge dst .. | .alloc dst .. | .launch dst .. | .stencil dst ..
    | .borrow dst .. | .spawn dst .. | .exchange dst .. | .wait _ (some dst)
    | .fieldAdd dst .. | .reduce dst .. | .broadcast dst .. | .fpField dst .. | .fpReduce dst .. | .reduceMax dst .. | .sum dst .. | .windowMax dst .. =>
      lines := lines.insert dst n
    | .startRead .. | .finishRead .. | .wait _ none | .close .. | .release .. | .print ..
    | .put .. | .add .. | .shardFill .. => pure ()
  return lines

/-- The logical binding stays consumed forever. Recover how it was consumed
    from the verified prefix, without changing the ownership calculus. -/
def State.explain (s : State) (words : List String) (d : Diagnostic) : Diagnostic := Id.run do
  let [name] := d.names | return d
  match d.code with
  | .unknownTicket | .invalidReference =>
    for (n, cmd) in s.history do
      match cmd with
      | .wait job _ =>
        if job == name then
          if let .unknownTicket := d.code then
            return diagnostic .alreadyWaited s!"already waited on {name} at line {n}" [name]
              (some "Remove the second wait")
          return diagnostic .consumedName s!"{name} was consumed by wait on line {n}" [name]
      | .split a b src _ =>
        if src == name then
          return diagnostic .consumedName s!"{name} was consumed by split on line {n}" [name]
            (some s!"Use the resulting slices {a} and {b} or merge them into a new owner")
      | .merge dst a b =>
        if a == name || b == name then
          return diagnostic .consumedName s!"{name} was consumed by merge on line {n}" [name]
            (some s!"The merged owner is {dst}")
      | .close win =>
        if win == name then
          let expectation := match words with
            | "close" :: _ | "window.put" :: _ | "window.add" :: _ | _ :: "=" :: "window.load" :: _ =>
              "expected an open window. "
            | _ => ""
          return diagnostic .consumedName s!"{expectation}{name} was closed on line {n}" [name]
      | .release src =>
        if src == name then
          return diagnostic .consumedName s!"{name} was released on line {n}" [name]
      | _ => pure ()
    return d
  | _ => return d

def step (source : Parser.Source) (s : State) (line : Parser.Line) : Except Diagnostic State :=
  line.check <| (do
    let instr ← resolve source s.context line.words
    return s.record (line.number, instr) (← execute source.system s.context instr)
  ).mapError (s.explain line.words)

def run (source : Parser.Source) : State → List Parser.Line → Except Diagnostic State
  | s, [] => .ok s
  | s, line :: rest => (step source s line).bind fun t => run source t rest

/-- Definitionally the result of `Context.event {} .init` with empty code. -/
def initial : State := { context := { world := .active 0 } }

/-- Group pending readers once, preserving newest-first order for each field. -/
def readersBySource (entries : List (String × Binding)) : Std.HashMap String (List String) :=
  entries.foldr (fun (name, b) readers => match b with
    | .pending _ (.request src) _ => readers.insert src (name :: readers.getD src [])
    | _ => readers) {}

def Context.leftover (c : Context) (readers : Std.HashMap String (List String))
    (name : String) : Binding → Option Diagnostic
  | .inputRead .. => none -- the task itself identifies the missing wait
  | .pending .. => some <| prerequisite .unjoinedOperation
      s!"unjoined operation {name} at ret void" "wait" [name]
  | .window _ w =>
    if w.route == .kernel then
      if name != kernelKey 0 (visibleJob name) then none else
      some <| prerequisite .unjoinedOperation s!"unjoined kernel {visibleJob name} at ret void" "wait" [visibleJob name]
    else some <| prerequisite .unclosedWindow s!"unclosed window {name} at ret void" "close" [name]
  | .returned _ w =>
    let d := c.uncommitted w s!"uncommitted contributions from {name} at ret void"
    some { d with names := name :: d.names }
  | .view v =>
    let msg := s!"unreleased allocation or slice {name} at ret void"
    if v.first != 0 || v.count != v.total then
      some <| diagnostic .unreleasedAllocation msg [name]
        (some "Merge the complete allocation before releasing it")
    else if c.env.loans.any (conflicts ⟨v, .write⟩) then
      some <| diagnostic .unreleasedAllocation msg [name] (some s!"Use 'release {name}' after returning its loans")
    else some <| prerequisite .unreleasedAllocation msg "release" [name]
  | .field _ _ .owned | .field _ _ .released | .consumed => none
  | .field .. =>
    let d := prerequisite .loanConflict s!"live borrow of {name} at ret void" "wait" (readers.getD name [])
    some { d with names := name :: d.names }

def State.shutdown (s : State) : Except Diagnostics Unit := do
  let mut c ← (s.context.event .drain).mapError Diagnostic.single
  let mut problems := #[]
  let entries := c.env.entries
  let readers := readersBySource entries
  for (name, binding) in entries do
    if let some d := c.leftover readers name binding then
      problems := problems.push (name, d)
    else if let .field _ _ .owned := binding then
      c ← (c.access name .release).mapError Diagnostic.single
  if let primary :: others := problems.toList then
    let lines := s.origins
    let locate := fun (item : String × Diagnostic) => { item.2 with line := lines[item.1]? }
    throw ⟨locate primary, others.map locate⟩
  c ← (c.event .finalize).mapError Diagnostic.single
  let _ ← (c.event .close).mapError Diagnostic.single
  return ()

def finish (source : Parser.Source) (s : State) : Except Diagnostics CheckedProgram := do
  s.shutdown
  (Program.check ⟨source.system, source.workers.map Prod.snd, s.code, none⟩).mapError fun message =>
    (diagnostic .resourceState message).single

def verify (source : Parser.Source) : Except Diagnostics CheckedProgram := do
  finish source (← (run source initial source.boot).mapError Diagnostic.single)

end Verify

def compileDetailed (source : String) : Except Diagnostics CheckedProgram :=
  (Parser.parse source).mapError Diagnostic.single >>= Verify.verify

def compile (source : String) : Except String CheckedProgram :=
  (compileDetailed source).mapError toString

end LLVOS
