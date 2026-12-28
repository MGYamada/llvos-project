module

public import LLVOS.Control.Protocol
public import LLVOS.Parser

public section

/-! A parameterized boot is stored before placement and before choosing a
    length. Register 3 is its read-only i64 parameter, following rank, size
    and nodes. Only the concrete, reverified Code reaches the backend. -/

namespace LLVOS.Control
open Lean

structure Parameter where
  name : String
  type : ScalarType := .i64
  deriving FromJson, ToJson

@[expose] def Parameter.maximum : Nat := 2^60 - 1

@[expose] def Parameter.register : Nat := 3

def Parameter.check (p : Parameter) : Except Diagnostic Unit := do
  unless p.type == .i64 do throw <| diagnostic .typeMismatch "expected an i64 @boot parameter"
  Parser.parameterName ("%" ++ p.name)

@[expose] def Parameter.initializer (n : Nat) : SSA.Expr :=
  .binary .add 64 (.lit 0) (.lit n.toUInt64)

/-- The scalar sees the same number as the extent, and its byte count
    fits the signed 64-bit displacement used by the runtime. -/
theorem Parameter.exact {n : Nat} (h : n ≤ maximum) (regs : Array UInt64) :
    ((initializer n).eval regs).toNat = n ∧ 8 * n < 2^63 := by
  unfold maximum at h
  have hm : SSA.mask 64 = -1 := by decide
  have lt : n < 2^64 := by omega
  constructor
  · simp [initializer, SSA.Expr.eval, SSA.Value.read, SSA.Binary.eval, hm,
      UInt64.and_neg_one, UInt64.zero_add, Nat.toUInt64, Nat.mod_eq_of_lt lt]
  · omega

/-- Parse the same argv entries on every rank, in the interpreter and at
    replay. Normalize to a number before comparing programs across ranks. -/
def Parameter.value (p : Parameter) (args : Array String) : Except Diagnostic Nat := do
  let hint := some s!"Use --llvos-arg={p.name}=VALUE with a decimal integer in 1..{maximum}"
  let mut result := none
  for arg in args do
    let ["--llvos-arg", key, raw] := arg.splitOn "=" |
      throw <| diagnostic .invalidArgument s!"invalid @boot argument '{arg}'" [] hint
    if key != p.name then throw <| diagnostic .invalidArgument s!"unknown @boot argument '{key}'" [] hint
    if result.isSome then throw <| diagnostic .duplicateName s!"duplicate @boot argument '{key}'" [] hint
    let some n := decimalNat? raw | throw <| diagnostic .invalidNumber s!"invalid value for {key}" [] hint
    unless 0 < n && n ≤ maximum do throw <| diagnostic .invalidRange s!"{key}={n} out of range" [] hint
    result := some n
  let some n := result | throw <| diagnostic .invalidArgument s!"missing @boot argument '{p.name}'" [] hint
  return n

structure LowerBound where
  minimum : Nat := 1
  line : Nat := 0
  deriving FromJson, ToJson

/-- During source checking, only explicit parameter allocations have a
    symbolic end. A fixed allocation at the largest legal size stays fixed.
    Keep lower bounds from erased splits and explicit subranges. -/
structure Shape where
  regions : Std.HashSet Nat := {}
  bound : LowerBound := {}

def Shape.require (s : Shape) (minimum line : Nat) : Shape :=
  if minimum > s.bound.minimum then { s with bound := ⟨minimum, line⟩ } else s

namespace Template

/-- None is the suffix from first to the parameter. A fixed-width prefix
    or subwindow keeps its original width when the allocation grows. -/
structure View where
  region : Nat
  first : Nat
  count? : Option Nat
  element? : Option ScalarType
  deriving FromJson, ToJson

@[expose] def View.bind (v : View) (n : Nat) : Slice :=
  ⟨v.region, n, v.first, v.count?.getD (n - v.first), false, v.element?⟩

/-- Rebinding never truncates an explicit width. A suffix is nonempty
    precisely when its offset is inside the allocation. -/
theorem View.valid (v : View) (n : Nat) :
    (0 < (v.bind n).count ∧ (v.bind n).stop ≤ (v.bind n).total) ↔
      match v.count? with
      | some width => 0 < width ∧ v.first + width ≤ n
      | none => v.first < n := by
  cases h : v.count? <;> simp [View.bind, Slice.stop, h] <;> omega

private def captureView (s : Shape) (v : Slice) : Option View := do
  guard (s.regions.contains v.region)
  let width := if v.stop == Parameter.maximum then none else some v.count
  return ⟨v.region, v.first, width, v.element?⟩

/-- Only instructions referring to a parameter-sized allocation need a
    distinct encoding. A fixed action keeps its ordinary numeric operands. -/
inductive Step where
  | fixed (action : Action)
  | alloc (id : Nat) (element? : Option ScalarType)
  | launch (ticket : Nat) (view : View) (worker : Nat) (value : Option UInt64) (arg : Option SSA.Value)
  | startRead (id : Nat) (view : View)
  | stencil (ticket : Nat) (dst : View) (source : Nat) (worker : Stencil) (arg : Option SSA.Value)
  | borrow (id : Nat) (view : View) (user : Target) (right : Right) (route : Route)
  | readRange (id : Nat) (view : View) (user : Target) (route : Route)
      (offset : SSA.Value) (count line : Nat)
  | shardSum (view : View) (dest : Nat)
  | shardFill (view : View) (field : Nat)
  deriving FromJson, ToJson

private def Step.capture? (s : Shape) (a : Action) : Option Step := do
  if let .readRange i w o c l := a then
    return .readRange i (← captureView s w.view) w.user w.route o c l
  let some (.memory op) := a.op? | none
  let arg := match a with | .apply _ v => some v | _ => none
  match op with
  | .alloc v => guard (s.regions.contains v.region) *> some (.alloc v.region v.element?)
  | .launch i v k x => return .launch i (← captureView s v) k x arg
  | .startRead i v => return .startRead i (← captureView s v)
  | .stencil i v r k => return .stencil i (← captureView s v) r k arg
  | .borrow i w => return .borrow i (← captureView s w.view) w.user w.right w.route
  | .shardSum v d => return .shardSum (← captureView s v) d
  | .shardFill v f => return .shardFill (← captureView s v) f
  | _ => none

private def applyArg (op : MemoryOp) : Option SSA.Value → Action
  | none => .resource (.memory op)
  | some x => .apply (.memory op) x

private def Step.bind (n : Nat) : Step → Action
  | .fixed a => a
  | .alloc i e => .resource (.memory (.alloc ⟨i, n, 0, n, false, e⟩))
  | .launch i v k x a => applyArg (.launch i (v.bind n) k x) a
  | .startRead i v => .resource (.memory (.startRead i (v.bind n)))
  | .stencil i v r k a => applyArg (.stencil i (v.bind n) r k) a
  | .borrow i v u r m => .resource (.memory (.borrow i ⟨v.bind n, u, r, m⟩))
  | .readRange i v u m o c l => .readRange i ⟨v.bind n, u, .read, m⟩ o c l
  | .shardSum v d => .resource (.memory (.shardSum (v.bind n) d))
  | .shardFill v f => .resource (.memory (.shardFill (v.bind n) f))

private def Step.minimum : Step → Nat
  | .fixed .. | .alloc .. => 1
  | .readRange _ v _ _ _ count _ => v.first + v.count?.getD count
  | .launch _ v .. | .startRead _ v | .stencil _ v .. | .borrow _ v ..
  | .shardSum v _ | .shardFill v _ => v.first + v.count?.getD 1

private def directArgument : Action → Bool
  | .apply _ (.reg id) | .readRange _ _ (.reg id) .. | .scratch (.store _ _ (.reg id)) =>
    id == Parameter.register
  | _ => false

structure Body where
  steps : Array Step
  edges : Array Edge
  deriving FromJson, ToJson

end Template

structure Template where
  parameter : Parameter
  bound : LowerBound
  layout : Layout
  workers : Array Worker
  choices : Array Choice
  scalar : SSA.Graph
  blocks : Array Template.Body
  deriving FromJson, ToJson

namespace Template

def version : Nat := 10

def encode (t : Template) : String :=
  (Json.mkObj [("template", toJson t), ("version", toJson version)]).compress

/-- The entry definition exists only during checking and execution. -/
def capture (parameter : Parameter) (s : Shape) (c : Code) : Template :=
  let scalar := c.scalar.modify 0 fun b => { b with body := b.body.extract 1 }
  let blocks := c.blocks.mapIdx fun i b =>
    let actions := if i == 0 then b.actions.extract 1 else b.actions
    Body.mk (actions.map fun a => (Step.capture? s a).getD (.fixed a)) b.edges
  ⟨parameter, s.bound, c.layout, c.workers, c.choices, scalar, blocks⟩

def usesShared (t : Template) : Bool :=
  t.blocks.any fun b => b.steps.any fun
    | .fixed (.resource (.memory (.alloc v))) => v.shared
    | _ => false

def instantiate (t : Template) (n : Nat) (policy : Option Launch) : Code :=
  let scalar := t.scalar.modify 0 fun b =>
    { b with body := #[(Parameter.register, Parameter.initializer n)] ++ b.body }
  let blocks := t.blocks.mapIdx fun i b =>
    let actions := b.steps.map (Step.bind n)
    Block.mk (if i == 0 then #[Action.calc] ++ actions else actions) b.edges
  ⟨t.layout, t.workers, t.choices, scalar, blocks, policy⟩

def bind (t : Template) (n : Nat) (policy : Option Launch := none) : Except Diagnostic Checked := do
  unless 0 < n && n ≤ Parameter.maximum do
    throw <| diagnostic .invalidRange s!"{t.parameter.name} must be in 1..{Parameter.maximum}"
  if n < t.bound.minimum then
    throw <| (diagnostic .invalidRange
      s!"{t.parameter.name}={n} is too small for this slice, expected at least {t.bound.minimum}").onLine t.bound.line
  let code := t.instantiate n policy
  let explain := fun why => diagnostic .resourceState s!"{t.parameter.name}={n}: {why}"
  let p ← code.check.mapError explain
  Protocol.validate p.code |>.mapError explain
  return p

/-- A successful binding refers to the requested extent and policy,
    including the lower bound left by erased source operations. Its
    admission proof and protocol check concern this exact graph. -/
theorem bind_exact (t : Template) (n : Nat) (policy : Option Launch) (p : Checked)
    (ok : t.bind n policy = .ok p) :
    0 < n ∧ n ≤ Parameter.maximum ∧ t.bound.minimum ≤ n ∧
      p.code = t.instantiate n policy ∧ Protocol.validate p.code = .ok () := by
  unfold bind at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bind.bind, Except.bind, Except.mapError] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i range enough
  refine ⟨range.1, range.2, Nat.le_of_not_lt enough, ?_⟩
  cases checked : (t.instantiate n policy).check with
  | error why => simp [checked] at ok
  | ok raw =>
    cases protocol : Protocol.validate raw.code with
    | error why => simp [checked, protocol] at ok
    | ok _ =>
      simp [checked, protocol, Pure.pure, Except.pure] at ok
      subst p
      refine ⟨?_, protocol⟩
      unfold Code.check at checked
      split at checked <;> cases checked
      rfl

/-- Reconstruct and check the graph at its largest admissible extent, then
    round-trip the tagged uses. Reject a fixed operation referring to a
    dynamic region, even when its literal length happens to match. -/
def check (t : Template) : Except String Unit := do
  t.parameter.check.mapError toString
  unless 0 < t.bound.minimum && t.bound.minimum ≤ Parameter.maximum &&
      (t.bound.minimum == 1) == (t.bound.line == 0) && t.bound.line < 2^64 do
    throw "invalid parameter lower bound"
  let p ← (t.instantiate Parameter.maximum none).check
  Protocol.validate p.code (some Parameter.register)
  let mut s : Shape := { bound := t.bound }
  for b in t.blocks, concrete in p.code.blocks do
    for step in b.steps do
      if step.minimum > t.bound.minimum then throw "parameter lower bound does not cover a slice"
      if let .alloc i _ := step then s := { s with regions := s.regions.insert i }
    if concrete.actions.any directArgument then throw "unsupported direct use of @boot parameter"
  unless (capture t.parameter s p.code).encode == t.encode do throw "invalid parameter use in control graph"

def decode (text : String) : Except String Template := do
  let json ← Json.parse text
  unless (← json.getObjValAs? Nat "version") == version do throw "unsupported LLVOS template version"
  let t ← json.getObjValAs? Template "template"
  unless t.encode == text do throw "noncanonical LLVOS template"
  t.check
  return t

end Template

/-- Launch/trace identity. Never admitted as an unbound file. Including
    the declaration protects replay even if the scalar is unused. -/
structure Invocation where
  template : Template
  value : Nat
  launch? : Option Launch := none
  deriving FromJson, ToJson

def Invocation.encode (i : Invocation) : String :=
  (Json.mkObj [("binding", toJson i), ("version", toJson Template.version)]).compress

def Invocation.prepare (t : Template) (args : Array String)
    (placement limit disabled : Option String) : Except String (Invocation × Checked) := do
  let n ← (t.parameter.value args).mapError toString
  let policy ← Launch.parse placement limit disabled
  let launch := if policy == {} then none else some policy
  return (⟨t, n, launch⟩, ← (t.bind n launch).mapError toString)

def Invocation.decode (text : String) : Except String Checked := do
  let json ← Json.parse text
  unless (← json.getObjValAs? Nat "version") == Template.version do throw "unsupported LLVOS binding version"
  let i ← json.getObjValAs? Invocation "binding"
  unless i.encode == text do throw "noncanonical LLVOS binding"
  i.template.check
  (i.template.bind i.value i.launch?).mapError toString

end LLVOS.Control
