module

public import LLVOS.Control.Protocol
public import LLVOS.Boot

public section

/-! A parameterized boot is stored before placement and before choosing a
    length. Read-only parameters start at register 3, after rank, size
    and nodes. Only the concrete, reverified Code reaches the backend. -/

namespace LLVOS.Control
open Lean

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

structure LowerBound where
  minimum : Nat := 0
  line : Nat := 0
  deriving FromJson, ToJson, Inhabited

/-- Track the parameter index for each symbolic allocation. Distinct
    lengths must remain distinct even when both are checked at maximum. -/
structure Shape where
  regions : Std.HashMap Nat Nat := {}
  bounds : Array LowerBound := #[]

def Shape.start (params : Array Parameter) : Shape :=
  { bounds := Array.replicate params.size { minimum := if Parameter.legacy params then 1 else 0 } }

def Shape.require (s : Shape) (region minimum line : Nat) : Shape := Id.run do
  let some idx := s.regions[region]? | return s
  return { s with bounds := s.bounds.modify idx fun bound =>
    if minimum > bound.minimum then ⟨minimum, line⟩ else bound }

def Shape.allocate (s : Shape) (region idx : Nat) : Shape :=
  Shape.require { s with regions := s.regions.insert region idx } region 1 0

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
  | lend (id : Nat) (view : View) (right : Right)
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
  | .lend i w => return .lend i (← captureView s w.view) w.right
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
  | .lend i v r => .resource (.memory (.lend i ⟨v.bind n, .all, r, .kernel⟩))
  | .readRange i v u m o c l => .readRange i ⟨v.bind n, u, .read, m⟩ o c l
  | .shardSum v d => .resource (.memory (.shardSum (v.bind n) d))
  | .shardFill v f => .resource (.memory (.shardFill (v.bind n) f))

private def Step.minimum : Step → Nat
  | .fixed .. | .alloc .. => 1
  | .readRange _ v _ _ _ count _ => v.first + v.count?.getD count
  | .launch _ v .. | .startRead _ v | .stencil _ v .. | .borrow _ v .. | .lend _ v ..
  | .shardSum v _ | .shardFill v _ => v.first + v.count?.getD 1

private def directArgument : Action → Bool
  | .apply (.memory (.dispatch ..)) _ => false
  | .apply _ (.reg id) | .readRange _ _ (.reg id) .. | .scratch (.store _ _ (.reg id)) =>
    id == Parameter.register
  | _ => false

structure Body where
  steps : Array Step
  edges : Array Edge
  deriving FromJson, ToJson

end Template

structure Template where
  parameters : Array Parameter
  bounds : Array LowerBound
  extents : Array (Nat × Nat)
  layout : Layout
  workers : Array Worker
  choices : Array Choice
  scalar : SSA.Graph
  blocks : Array Template.Body
  deriving FromJson, ToJson

namespace Template

/-- ABI 10 already has a unique, implicit binding for every dynamic region.
    Use its original encoding byte-for-byte, including inside trace headers. -/
structure V10 where
  parameter : Parameter
  bound : LowerBound
  layout : Layout
  workers : Array Worker
  choices : Array Choice
  scalar : SSA.Graph
  blocks : Array Template.Body
  deriving FromJson, ToJson

def version (t : Template) : Nat := if Parameter.legacy t.parameters then 10 else 11

def legacy (t : Template) : V10 :=
  ⟨t.parameters[0]!, t.bounds[0]!, t.layout, t.workers, t.choices, t.scalar, t.blocks⟩

private def extentTable (s : Shape) : Array (Nat × Nat) :=
  s.regions.toArray.qsort (fun a b => a.1 < b.1)

def V10.upgrade (old : V10) : Except String Template := do
  unless old.parameter.type == "i64" do throw "expected an i64 @boot parameter"
  let mut s : Shape := { bounds := #[old.bound] }
  for b in old.blocks do
    for step in b.steps do
      if let .alloc region _ := step then s := s.allocate region 0
  return ⟨#[old.parameter], #[old.bound], extentTable s, old.layout, old.workers,
    old.choices, old.scalar, old.blocks⟩

def encode (t : Template) : String :=
  let body := if t.version == 10 then toJson t.legacy else toJson t
  (Json.mkObj [("template", body), ("version", toJson t.version)]).compress

/-- Entry definitions exist only during checking and execution. -/
def capture (params : Array Parameter) (s : Shape) (c : Code) : Template :=
  let scalar := c.scalar.modify 0 fun b => { b with body := b.body.extract params.size }
  let blocks := c.blocks.mapIdx fun i b =>
    let actions := if i == 0 then b.actions.extract params.size else b.actions
    Body.mk (actions.map fun a => (Step.capture? s a).getD (.fixed a)) b.edges
  ⟨params, s.bounds, extentTable s, c.layout, c.workers, c.choices, scalar, blocks⟩

def usesShared (t : Template) : Bool :=
  t.blocks.any fun b => b.steps.any fun
    | .fixed (.resource (.memory (.alloc v))) => v.shared
    | _ => false

private def Step.region? : Step → Option Nat
  | .fixed .. => none
  | .alloc i _ => some i
  | .readRange _ v .. | .launch _ v .. | .startRead _ v | .stencil _ v .. | .borrow _ v .. | .lend _ v ..
  | .shardSum v _ | .shardFill v _ => some v.region

def maximums (t : Template) : Array Nat :=
  t.parameters.mapIdx fun i p =>
    if t.bounds[i]?.any (·.minimum > 0) then Parameter.maximum else 2^p.bits - 1

def instantiate (t : Template) (values : Array Nat) (policy : Option Launch) : Code :=
  let extents := t.extents.foldl (init := ({} : Std.HashMap Nat Nat)) fun m (region, idx) =>
    m.insert region (values[idx]?.getD 0)
  let init := t.parameters.mapIdx fun i p =>
    let n := values[i]?.getD 0
    -- A select copies the supplied bits, including -0 and NaN payloads.
    let expr : SSA.Expr := match p.float? with
      | some t => .fpSelect t (.lit 1) (.lit n.toUInt64) (.lit 0)
      | none => if p.bits == 64 then Parameter.initializer n else
          .binary .add p.bits (.lit 0) (.lit n.toUInt64)
    (Parameter.register + i, expr)
  let scalar := t.scalar.modify 0 fun b =>
    { b with body := init ++ b.body }
  let blocks := t.blocks.mapIdx fun i b =>
    let actions := b.steps.map fun step =>
      step.bind ((step.region?.bind fun r => extents[r]?).getD 0)
    Block.mk (if i == 0 then Array.replicate init.size Action.calc ++ actions else actions) b.edges
  ⟨t.layout, t.workers, t.choices, scalar, blocks, policy⟩

/-- These bounds apply independently to every occurrence. The minimum
    is nonzero precisely for an allocation extent or the ABI 10 parameter. -/
structure ValidValues (t : Template) (values : Array Nat) : Prop where
  arity : values.size = t.parameters.size
  shape : t.bounds.size = values.size
  ranges : ∀ {i : Nat} {p : Parameter} {b : LowerBound} {n : Nat}, t.parameters[i]? = some p → t.bounds[i]? = some b →
    values[i]? = some n → b.minimum ≤ n ∧
      (0 < b.minimum → 0 < n ∧ n ≤ Parameter.maximum) ∧
      (b.minimum = 0 → n < 2^p.bits)

/-- The order of the command-line options does not affect the identity.
    Keep the source declaration order for register assignment and replay. -/
def arguments (t : Template) (args : Array String) :
    Except Diagnostic (Array Nat) := do
  let params := t.parameters
  let names := params.map (·.name)
  let hint := if Parameter.legacy params then
      params[0]?.bind fun p => t.bounds[0]?.bind fun b => p.hint b.minimum
    else some ("Supply one --llvos-arg=NAME=VALUE for each of " ++ String.intercalate ", " names.toList)
  let mut fields : Std.HashMap String String := {}
  for arg in args do
    let ["--llvos-arg", key, raw] := arg.splitOn "=" |
      throw <| diagnostic .invalidArgument s!"invalid @boot argument '{arg}'" [] hint
    unless names.contains key do throw <| diagnostic .invalidArgument s!"unknown @boot argument '{key}'" [] hint
    if fields.contains key then throw <| diagnostic .duplicateName s!"duplicate @boot argument '{key}'" [] hint
    fields := fields.insert key raw
  (params.zip t.bounds).mapM fun (p, bound) => do
    let some raw := fields[p.name]? |
      throw <| diagnostic .invalidArgument s!"missing @boot argument '{p.name}'" [] hint
    if let some ty := p.float? then
      let value ← (Parser.floatLiteral ty raw).mapError fun d =>
        {d with reason := s!"@boot argument {p.name}: {d.reason}"}
      return value.toNat
    if p.type == "i1" && raw == "true" then return 1
    if p.type == "i1" && raw == "false" then return 0
    let some n := decimalNat? raw |
      throw <| diagnostic .invalidNumber s!"invalid value for {p.name} ({p.type})" [] (p.hint bound.minimum)
    return n

private def problem (p : Parameter) (bound : LowerBound) (n : Nat) : Option Diagnostic :=
  let extent := bound.minimum > 0
  let limit := if extent then Parameter.maximum else 2^p.bits - 1
  if (extent && n == 0) || n > limit then
    some <| diagnostic .invalidRange s!"{p.name}={n} out of range for {p.type}" [] (p.hint bound.minimum)
  else if n < bound.minimum then
    some <| (diagnostic .invalidRange
      s!"{p.name}={n} is too small for this slice, expected at least {bound.minimum}").onLine bound.line
  else none

private def problemAt (t : Template) (values : Array Nat) (i : Nat) : Option Diagnostic := do
  problem (← t.parameters[i]?) (← t.bounds[i]?) (← values[i]?)

def validateValues (t : Template) (values : Array Nat) : Except Diagnostic Unit :=
  if values.size = t.parameters.size ∧ t.bounds.size = values.size then
    match (Array.range values.size).findSome? (problemAt t values) with
    | some d => .error d
    | none => .ok ()
  else .error <| diagnostic .invalidArgument "wrong number of @boot arguments"

theorem validate_exact {t : Template} {values : Array Nat}
    (ok : t.validateValues values = .ok ()) : t.ValidValues values := by
  unfold validateValues at ok
  split at ok <;> try contradiction
  rename_i sizes
  split at ok <;> try contradiction
  rename_i valid
  refine ⟨sizes.1, sizes.2, ?_⟩
  intro i p b n param bound value
  have h := Array.findSome?_eq_none_iff.mp valid i
    (Array.mem_range.mpr (Array.getElem?_eq_some_iff.mp value).choose)
  simp [problemAt, param, bound, value] at h
  have pos : 0 < 2^p.bits := Nat.two_pow_pos _
  by_cases extent : 0 < b.minimum <;>
    simp [problem, extent] at h <;> grind

def bind (t : Template) (values : Array Nat) (policy : Option Launch := none) : Except Diagnostic Checked := do
  t.validateValues values
  let code := t.instantiate values policy
  let summary := String.intercalate ", " ((t.parameters.zip values).toList.map fun (p, n) => s!"{p.name}={n}")
  let explain := fun why => diagnostic .resourceState s!"{summary}: {why}"
  let p ← code.check.mapError explain
  Protocol.validate p.code |>.mapError explain
  return p

/-- The range checks, admission proof and protocol check concern the
    exact graph for the supplied argument vector and launch policy. -/
theorem bind_exact (t : Template) (values : Array Nat) (policy : Option Launch) (p : Checked)
    (ok : t.bind values policy = .ok p) :
    t.ValidValues values ∧ p.code = t.instantiate values policy ∧
      Protocol.validate p.code = .ok () := by
  unfold bind at ok
  simp only [Bind.bind, Except.bind, Except.mapError] at ok
  cases valid : t.validateValues values with
  | error why => simp [valid] at ok
  | ok _ =>
    refine ⟨validate_exact valid, ?_⟩
    cases checked : (t.instantiate values policy).check with
    | error why => simp [valid, checked] at ok
    | ok raw =>
      cases protocol : Protocol.validate raw.code with
      | error why => simp [valid, checked, protocol] at ok
      | ok _ =>
        simp [valid, checked, protocol, Pure.pure, Except.pure] at ok
        subst p
        refine ⟨?_, protocol⟩
        unfold Code.check at checked
        split at checked <;> cases checked
        rfl

/-- Reconstruct at the largest admissible extents, then round-trip every
    tagged use. A fixed operation may never hide a parameter-sized view.
    The extent table must cover exactly the symbolic allocations. -/
def check (t : Template) : Except String Unit := do
  unless !t.parameters.isEmpty && t.parameters.size == t.bounds.size do throw "invalid @boot signature"
  let mut names : Std.HashSet String := {}
  for p in t.parameters do
    p.check.mapError toString
    if names.contains p.name then throw s!"duplicate @boot parameter %{p.name}"
    names := names.insert p.name
  let table := t.extents.foldl (init := ({} : Std.HashMap Nat Nat)) fun m (r, idx) => m.insert r idx
  let mut s := Shape.start t.parameters
  for b in t.blocks do
    for step in b.steps do
      if let .alloc r _ := step then
        let some i := table[r]? | throw "missing allocation extent"
        unless t.parameters[i]?.any (·.type == "i64") do throw "allocation requires an i64 @boot parameter"
        s := s.allocate r i
  unless extentTable s == t.extents do throw "invalid parameter extent table"
  for expected in s.bounds, bound in t.bounds do
    unless (expected.minimum == 0) == (bound.minimum == 0) && bound.minimum ≤ Parameter.maximum &&
        (bound.minimum ≤ 1) == (bound.line == 0) && bound.line < 2^64 do
      throw "invalid parameter lower bound"
  for b in t.blocks do
    for step in b.steps do
      let some r := step.region? | continue
      let some i := s.regions[r]? | throw "unbound parameter region"
      unless t.bounds[i]?.any (·.minimum ≥ step.minimum) do throw "parameter lower bound does not cover a slice"
  let p ← (t.instantiate t.maximums none).check
  Protocol.validate p.code t.parameters.size
  if t.version == 10 && p.code.blocks.any (fun b => b.actions.any directArgument) then
    throw "unsupported direct use of @boot parameter"
  unless (capture t.parameters { s with bounds := t.bounds } p.code).encode == t.encode do
    throw "invalid parameter use in control graph"

def decode (text : String) : Except String Template := do
  let json ← Json.parse text
  let version ← json.getObjValAs? Nat "version"
  let t ← match version with
    | 10 => do (← json.getObjValAs? V10 "template").upgrade
    | 11 => do
      let body ← json.getObjVal? "template"
      if (body.getObjVal? "parameters").isOk then fromJson? (α := Template) body
      else throw "unsupported LLVOS template version"
    | _ => throw "unsupported LLVOS template version"
  unless version == t.version do throw "unsupported LLVOS template version"
  t.check
  unless t.encode == text do throw "noncanonical LLVOS template"
  return t

end Template

/-- Launch/trace identity includes every argument, even unused scalars. -/
structure Invocation where
  template : Template
  values : Array Nat
  launch? : Option Launch := none
  deriving FromJson, ToJson

structure Invocation.V10 where
  template : Template.V10
  value : Nat
  launch? : Option Launch := none
  deriving FromJson, ToJson

def Invocation.encode (i : Invocation) : String :=
  let body := if i.template.version == 10 then
      toJson (Invocation.V10.mk i.template.legacy i.values[0]! i.launch?)
    else toJson i
  (Json.mkObj [("binding", body), ("version", toJson i.template.version)]).compress

def Invocation.prepare (t : Template) (args : Array String)
    (placement limit disabled : Option String) : Except String (Invocation × Checked) := do
  let values ← (t.arguments args).mapError toString
  let policy ← Launch.parse placement limit disabled
  let launch := if policy == {} then none else some policy
  return (⟨t, values, launch⟩, ← (t.bind values launch).mapError toString)

def Invocation.decode (text : String) : Except String Checked := do
  let json ← Json.parse text
  let version ← json.getObjValAs? Nat "version"
  let i ← match version with
    | 10 => do
      let old ← json.getObjValAs? V10 "binding"
      pure (Invocation.mk (← old.template.upgrade) #[old.value] old.launch?)
    | 11 => json.getObjValAs? Invocation "binding"
    | _ => throw "unsupported LLVOS binding version"
  unless version == i.template.version do throw "unsupported LLVOS binding version"
  i.template.check
  let p ← (i.template.bind i.values i.launch?).mapError toString
  unless i.encode == text do throw "noncanonical LLVOS binding"
  return p

end LLVOS.Control
