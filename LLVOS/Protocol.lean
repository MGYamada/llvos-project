module

public import LLVOS.Checked
public import LLVOS.Butterfly
import Std.Data.HashMap.Basic

public section

/-! The launch size binds a checked symbolic program to a finite logical
    system. Project its ordered instructions through the placement. Local
    code generation and the offline checker consume the same projections. -/

namespace LLVOS.Protocol
open FinSystem

/-- An absent logical endpoint is a boundary. A present endpoint with
    no remote rank is a local copy, including a self-neighbor. -/
structure Channel where
  pid : Nat
  source : Option Nat
  destination : Option Nat
  recvRank : Option Nat
  sendRank : Option Nat
  deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

/-- The CPU adapter has no relay operation. Requiring this witness prevents
    a general path from being silently truncated during code generation. -/
structure Direct (S : FinSystem) (n : Nat) where
  placement : Placement S (.flat n)
  index : S.Node → Nat
  injective : ∀ {x y}, index x = index y → x = y
  short : ∀ e, (placement.route e).edges.length ≤ 1
  windows : WindowSupport := {}

variable {S : FinSystem} {n : Nat}

def Direct.flat (n : Nat) : Direct (.flat n) n where
  placement := .id _
  index := (·.val)
  injective := Fin.ext
  short _ := Nat.le_refl 1

private theorem direct_length (x y : Fin n) : (FinSystem.direct x y).edges.length ≤ 1 := by
  by_cases he : x = y
  · subst y; simp [Path.edges]
  · simp [FinSystem.direct, he, Path.single, Path.edges, List.length]

/-- Realize the validated PID table as a morphism with complete, duplicate-free
    fibers. The table may assign many or zero PIDs to a rank. -/
def Direct.byPid (S : FinSystem) (index : S.Node → Nat)
    (inj : ∀ {x y}, index x = index y → x = y) (rank : Nat → Fin n)
    (windows : WindowSupport) : Direct S n where
  placement := Placement.indexed S fun x => rank (index x)
  index := index
  injective := inj
  windows := windows
  short _ := direct_length _ _

def Direct.ring (m n : Nat) (positive : 0 < n) : Direct (.ring m) n where
  placement := .roundRobin m n positive
  index := (·.val)
  injective := Fin.ext
  short _ := direct_length _ _

/-- Keep the constant-time identity and sparse cyclic inverse when no
    placement is supplied, even with a host limit or route restrictions. -/
def Direct.configure (d : Direct S n) (rank : Nat → Fin n) (policy : Launch) : Direct S n :=
  if policy.placement.isSome then .byPid S d.index d.injective rank policy.windows
  else { d with windows := policy.windows }

/-- Optional admission for a user-supplied placement. Built-in layouts
    provide a proof directly and never enumerate the edges of Flat. -/
def Direct.check (φ : Placement S (.flat n)) (index : S.Node → Nat)
    (inj : ∀ {x y}, index x = index y → x = y) : Except String (Direct S n) :=
  if ok : (S.edges.list ()).all (fun e => (φ.route e).edges.length ≤ 1) = true then
    .ok ⟨φ, index, inj, fun e => of_decide_eq_true (List.all_eq_true.mp ok e (S.edges.complete e)), {}⟩
  else .error "CPU projection requires zero-hop or one-hop routes"

theorem Direct.route_eq (d : Direct S n) (e : S.Edge) :
    d.placement.route e = FinSystem.direct (d.placement.node (S.src e))
      (d.placement.node (S.dst e)) :=
  direct_of_short _ (d.short e)

def Direct.rank (d : Direct S n) (x : S.Node) : Nat := (d.placement.node x).val

theorem Direct.rank_eq_iff (d : Direct S n) (x y : S.Node) :
    d.rank x = d.rank y ↔ d.placement.node x = d.placement.node y :=
  ⟨Fin.ext, congrArg Fin.val⟩

def peer (here there : Nat) : Option Nat := if here = there then none else some there

def Direct.channel (d : Direct S n) (e : Port S) (x : S.Node) : Channel :=
  ⟨d.index x, (e.source x).map d.index, (e.target x).map d.index,
    (e.source x).bind fun y => peer (d.rank x) (d.rank y),
    (e.target x).bind fun y => peer (d.rank x) (d.rank y)⟩

/-- Present endpoints retain the same logical edge and physical peer pair. -/
theorem Direct.endpoints (d : Direct S n) (e : Port S) (x y : S.Node)
    (sent : e.target x = some y) :
    let tx := d.channel e x
    let rx := d.channel e y
    some tx.pid = rx.source ∧ tx.destination = some rx.pid ∧
      ((tx.sendRank = none ∧ rx.recvRank = none) ∨
       (tx.sendRank = some (d.rank y) ∧ rx.recvRank = some (d.rank x))) := by
  have inv := (e.matched x y).mp sent
  by_cases h : d.rank x = d.rank y
  · simp [channel, peer, sent, inv, h]
  · simp [channel, peer, sent, inv, h, Ne.symm h]

theorem Direct.remote (d : Direct S n) (e : Port S) (x y : S.Node)
    (sent : e.target x = some y) (ne : d.placement.node x ≠ d.placement.node y) :
    (d.channel e x).sendRank = some (d.rank y) ∧
    (d.channel e y).recvRank = some (d.rank x) := by
  have ranks : d.rank x ≠ d.rank y := fun eq => ne (Fin.ext eq)
  rcases (d.endpoints e x y sent).2.2 with localCopy | hop
  · simp [channel, peer, sent, ranks] at localCopy
  · exact hop

theorem Direct.boundary (d : Direct S n) (e : Port S) (y : S.Node)
    (missing : e.source y = none) :
    (d.channel e y).source = none ∧ (d.channel e y).recvRank = none := by
  simp [channel, missing]

/-- World collects one unsigned i64 per physical rank. A join counts
    completed PIDs, including a zero from an idle rank. A sum names the
    input field as well as its result site and the owner of PID zero. -/
inductive Collective (Root : Type) where
  | join (ticket : Nat) (members : Target) (dest : Option Nat)
  | sum (site input : Nat) (root : Root)
  | broadcast (site input : Nat) (root : Root)
  deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

/-- Global steps carry an actual FinSystem exchange and a logical root.
    Local steps carry the projected endpoints and a physical root. Keep
    storage commands symbolic until route and capacity selection. -/
inductive Step (Links Root : Type) where
  | spawn (ticket worker : Nat) (arg : Arg) (target : Target)
  | exchange (ticket input : Nat) (dir : Direction) (links : Links)
  | world (call : Collective Root)
  | fieldAdd (dest left right : Nat)
  | fpField (dest left right : Nat) (ty : ScalarType) (op : FieldOp)
  | fpReduce (dest src : Nat) (ty : ScalarType)
  | reduceMax (dest src : Nat) (ty : ScalarType)
  | print (field : Nat)
  | release (field : Nat)
  | memory (action : MemoryOp)
  deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

abbrev GlobalStep (S : FinSystem) := Step (Port S) S.Node
abbrev LocalStep := Step (List Channel) Nat

structure Plan (S : FinSystem) (n : Nat) where
  transport : Direct S n
  steps : List (GlobalStep S)
  types : Array ScalarType
  nodes : Nat
  owner : Nat → Fin n

/-- Each pair is projected only on its endpoint ranks. When these coincide
    the rank performs one local addition and issues no MPI request. -/
structure Pair where
  left : Nat
  right : Nat
  leftRank : Nat
  rightRank : Nat
  deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

structure Projection where
  pids : List Nat
  steps : List LocalStep
  types : Array ScalarType
  rounds : Array (Array Pair)
  root : Nat
  deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

def Plan.ty (p : Plan S n) (site : Nat) : ScalarType := p.types[site]!
def Projection.ty (p : Projection) (site : Nat) : ScalarType := p.types[site]!

/-- Local survivors are visited in PID order. At each stage a left child
    stays active, including an unpaired tail. A right child retires after
    sending its value, or is consumed by the local left child. Avoid building
    any global PID table, especially for a sparse round-robin allocation. -/
def pairRounds (nodes : Nat) (owner : Nat → Fin n) (r : Fin n) (pids : List Nat) :
    Array (Array Pair) := Id.run do
  let mut active := pids.mergeSort.toArray
  let mut rounds := #[]
  let mut stride := 1
  for _ in [:Butterfly.height nodes] do
    let mut next := #[]
    let mut pairs := #[]
    for pid in active do
      if pid &&& stride == 0 then
        next := next.push pid
        let right := pid + stride
        if right < nodes then
          pairs := pairs.push (Pair.mk pid right r.val (owner right).val)
      else
        let left := pid - stride
        let peer := owner left
        if peer != r then
          pairs := pairs.push (Pair.mk left pid peer.val r.val)
    active := next
    rounds := rounds.push pairs
    stride := stride * 2
  return rounds

def Direct.collective (d : Direct S n) : Collective S.Node → Collective Nat
  | .join ticket members dest => .join ticket members dest
  | .sum site input root => .sum site input (d.rank root)
  | .broadcast site input root => .broadcast site input (d.rank root)

def Direct.channels (d : Direct S n) (e : Port S) (r : Fin n) : List Channel :=
  (d.placement.fiber r).map (d.channel e)

private theorem peer_eq_some {a b : Fin n} (h : a ≠ b) (c : Fin n) :
    peer a.val c.val = some b.val ↔ c = b := by
  simp only [peer, Fin.ext_iff] at *
  split <;> simp_all <;> omega

private theorem filterMap_congr {α β : Type} {f g : α → Option β} {xs : List α}
    (eq : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons, List.filterMap_cons, eq x (by simp), ih (fun y hy => eq y (by simp [hy]))]

/-- Read the two posting queues from the actual projected table. For
    distinct physical ranks, sorting by logical source yields an identical
    sequence, even when a single MPI tag is reused for parallel messages. -/
theorem Direct.channel_fifo (d : Direct S n) (e : Port S) (a b : Fin n) (h : a ≠ b) :
    (((d.channels e a).filter fun c => c.sendRank == some b.val).map (·.pid)).mergeSort =
    (((d.channels e b).filter fun c => c.recvRank == some a.val).filterMap (·.source)).mergeSort := by
  let _ : DecidableEq (FinSystem.flat n).Node := inferInstanceAs (DecidableEq (Fin n))
  have tx : ((d.channels e a).filter fun c => c.sendRank == some b.val).map (·.pid) =
      (e.sends d.placement a b).map d.index := by
    unfold channels Port.sends
    rw [List.filter_map, List.map_map]
    apply congrArg (List.map d.index)
    apply List.filter_congr
    intro x hx
    have here := (d.placement.mem_fiber x a).mp hx
    apply Bool.eq_iff_iff.mpr
    cases he : e.target x with
    | none => simp [Function.comp, channel, he]
    | some y =>
      simp [Function.comp, channel, rank, here, he]
      exact (peer_eq_some h _).trans ⟨congrArg some, Option.some.inj⟩
  have rx : ((d.channels e b).filter fun c => c.recvRank == some a.val).filterMap (·.source) =
      (e.receives d.placement a b).map d.index := by
    unfold channels Port.receives
    rw [List.filterMap_filter, List.filterMap_map, List.filter_filterMap, List.map_filterMap]
    apply filterMap_congr
    intro y hy
    have here := (d.placement.mem_fiber y b).mp hy
    cases he : e.source y with
    | none => simp [Function.comp, channel, he]
    | some x =>
      simp [Function.comp, channel, rank, here, he, Option.filter]
      apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
      apply propext
      refine (peer_eq_some (Ne.symm h) (d.placement.node x)).trans ?_
      exact (@decide_eq_true_iff _ (decEq (α := Fin n) (d.placement.node x) a)).symm
  rw [tx, rx]
  exact e.peer_fifo d.placement d.index a b

def Direct.projectStep (d : Direct S n) (r : Fin n) : GlobalStep S → LocalStep
  | .spawn ticket k arg target => .spawn ticket k arg target
  | .exchange ticket input dir e =>
    .exchange ticket input dir (d.channels e r)
  | .world c => .world (d.collective c)
  | .fieldAdd dest a b => .fieldAdd dest a b
  | .fpField dest a b ty op => .fpField dest a b ty op
  | .reduceMax dest src ty => .reduceMax dest src ty
  | .fpReduce dest src ty => .fpReduce dest src ty
  | .print site => .print site
  | .release site => .release site
  | .memory action => .memory action

def Plan.project (p : Plan S n) (r : Fin n) : Projection :=
  let pids := (p.transport.placement.fiber r).map p.transport.index
  let rounds := if p.steps.any (· matches .fpReduce .. | .reduceMax ..) then
      pairRounds p.nodes p.owner r pids else #[]
  ⟨pids, p.steps.map (p.transport.projectStep r), p.types, rounds, (p.owner 0).val⟩

/-- Projection neither loses a logical participant nor duplicates one.
    The statement compares identities, not just the size of a group. -/
theorem Plan.partition (p : Plan S n) :
    ((List.finRange n).flatMap fun r => (p.project r).pids).Perm
      ((S.nodes.list ()).map p.transport.index) := by
  have h := p.transport.placement.partition.map p.transport.index
  rw [List.map_flatMap] at h
  exact h

theorem Plan.unique_pids (p : Plan S n) :
    ((List.finRange n).flatMap fun r => (p.project r).pids).Nodup := by
  apply p.partition.nodup_iff.mpr
  apply List.pairwise_map.mpr
  exact S.nodes.nodup.imp fun ne h => ne (p.transport.injective h)

/-- One logical wire item. The CPU exchange adapter uses one i64 on
    World tag 0. MPI cannot distinguish the other fields in this key. -/
structure Message where
  ticket : Nat
  input : Nat
  direction : Direction
  source : Nat
  deriving Repr, DecidableEq

inductive Queue where
  | sends | receives

def traffic (q : Queue) (other : Nat) : LocalStep → List Message
  | .exchange id src dir rows =>
    let rows : List Channel := rows
    let ids : List Nat := match q with
      | .sends => (rows.filter fun c => c.sendRank == some other).map (·.pid)
      | .receives => (rows.filter fun c => c.recvRank == some other).filterMap (·.source)
    ids.mergeSort.map fun pid => ⟨id, src, dir, pid⟩
  | _ => []

def Projection.queue (projection : Projection) (q : Queue) (other : Nat) : List Message :=
  projection.steps.flatMap (traffic q other)

/-- Concatenate queues in issue order. Several exchanges may be outstanding
    simultaneously, and their waits may occur in a different order. -/
theorem Plan.fifo (p : Plan S n) (a b : Fin n) (h : a ≠ b) :
    (p.project a).queue .sends b.val = (p.project b).queue .receives a.val := by
  simp only [Projection.queue, project, List.flatMap_map]
  apply congrArg (fun f : GlobalStep S → List Message => p.steps.flatMap f)
  funext step
  cases step with
  | exchange id src dir e =>
    exact congrArg (List.map (fun pid => Message.mk id src dir pid))
      (p.transport.channel_fifo e a b h)
  | _ => rfl

/-- World calls and memory-protocol events are ordered globally. The
    adapter later expands a logical memory event into zero or more MPI
    operations. This trace makes no assertion about those internal calls. -/
inductive Obligation where
  | world (call : Collective Nat)
  | memory (action : MemoryOp)
  deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

def Projection.obligations (q : Projection) : List Obligation :=
  q.steps.filterMap fun step => match step with
    | .world c => some (.world c)
    | .memory op => some (.memory op)
    | _ => none

theorem Plan.agreement (p : Plan S n) (a b : Fin n) :
    (p.project a).obligations = (p.project b).obligations := by
  simp only [Projection.obligations, Plan.project, List.filterMap_map]
  apply congrArg (fun f : GlobalStep S → Option Obligation => p.steps.filterMap f)
  funext step
  cases step <;> rfl

/-- Replay an independently supplied family against the plan, preserving
    site IDs, input fields, participant multiplicity, order and local copies.
    Production projection stays lazy. Only the offline checker visits all ranks. -/
def Plan.accepts (p : Plan S n) (family : Fin n → Projection) : Bool :=
  (List.finRange n).all fun r => decide (family r = p.project r)

theorem Plan.accepts_iff (p : Plan S n) (family : Fin n → Projection) :
    p.accepts family = true ↔ ∀ r, family r = p.project r := by
  simp [accepts, List.all_eq_true]

theorem Plan.accepted_agreement (p : Plan S n) (family : Fin n → Projection)
    (ok : p.accepts family = true) (a b : Fin n) :
    (family a).obligations = (family b).obligations := by
  have h := (p.accepts_iff family).mp ok
  rw [h a, h b, p.agreement a b]

theorem Plan.accepted_fifo (p : Plan S n) (family : Fin n → Projection)
    (ok : p.accepts family = true) (a b : Fin n) (h : a ≠ b) :
    (family a).queue .sends b.val = (family b).queue .receives a.val := by
  rw [funext ((p.accepts_iff family).mp ok)]
  exact p.fifo a b h

theorem Plan.accepted_partition (p : Plan S n) (family : Fin n → Projection)
    (ok : p.accepts family = true) :
    ((List.finRange n).flatMap fun r => (family r).pids).Perm
      ((S.nodes.list ()).map p.transport.index) := by
  rw [funext ((p.accepts_iff family).mp ok)]
  exact p.partition

/-- Index the borrower of each window result once, including results
    that cross a block boundary. Ordinary reductions always use PID 0. -/
private def roots {α : Type} (ops : List Op) (node : Nat → α) : Nat → α := Id.run do
  let mut users : Std.HashMap Nat Nat := {}
  for op in ops do
    match op with
    | .memory (.borrow id w) =>
      if let .one pid := w.user then users := users.insert id pid
    | .memory (.sum id dest) | .memory (.maximum id dest) => users := users.insert dest (users[id]?.getD 0)
    | _ => pure ()
  return fun site => node (users[site]?.getD 0)

private def linearRoot (ops : List Op) (m : Nat) (hm : 0 < m) : Nat → Fin m :=
  roots ops fun pid => ⟨pid % m, Nat.mod_lt _ hm⟩

private def gridRoot (ops : List Op) (rows cols : Nat) (h : 0 < rows ∧ 0 < cols) :
    Nat → Fin rows × Fin cols :=
  roots ops fun pid => (⟨pid / cols % rows, Nat.mod_lt _ h.1⟩, ⟨pid % cols, Nat.mod_lt _ h.2⟩)

private def bindStep (root : Nat → S.Node) (exchange : Option (Direction → Port S)) :
    Op → Except String (GlobalStep S)
  | .spawn id worker arg target => .ok (.spawn id worker arg target)
  | .exchange id src dir => do
    let some flow := exchange | throw "exchange requires a ring or grid"
    return .exchange id src dir (flow dir)
  | .wait id t dest => .ok (.world (.join id t dest))
  | .fieldAdd id a b => .ok (.fieldAdd id a b)
  | .fpField id a b ty op => .ok (.fpField id a b ty op)
  | .reduceMax id src ty => .ok (.reduceMax id src ty)
  | .fpReduce id src ty => .ok (.fpReduce id src ty)
  | .reduce id src => .ok (.world (.sum id src (root id)))
  | .broadcast id src => .ok (.world (.broadcast id src (root src)))
  | .print id => .ok (.print id)
  | .release id => .ok (.release id)
  | .memory op => .ok (.memory op)

@[expose] def system (n : Nat) : Layout → FinSystem
  | .flat => .flat n
  | .ring count => .ring ((Layout.ring count).size n)
  | .grid rows cols pr pc => .grid rows cols pr pc

/-- The numeric checker restricts grid instructions to the four Cartesian
    directions before binding. A vertical shift changes the row coordinate. -/
def gridPort (rows cols : Nat) (pr pc : Bool) (dir : Direction) : Port (grid rows cols pr pc) :=
  match dir with
  | .north | .south => (Port.axisPort rows pr dir.side).left (axis cols pc)
  | _ => Port.right (axis rows pr) (Port.axisPort cols pc dir.side)

def gridPid {rows cols : Nat} (x : Fin rows × Fin cols) : Nat := cols * x.1.val + x.2.val

theorem gridPid_injective {rows cols : Nat} {x y : Fin rows × Fin cols}
    (eq : gridPid x = gridPid y) : x = y := by
  apply Prod.ext <;> apply Fin.ext
  · have h := congrArg (· / cols) eq
    simpa [gridPid, Nat.mul_add_div x.2.pos, Nat.div_eq_of_lt x.2.isLt, Nat.div_eq_of_lt y.2.isLt] using h
  · have h := congrArg (· % cols) eq
    simpa [gridPid, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt, Nat.mod_eq_of_lt y.2.isLt] using h

def resolve (types : Array ScalarType) (ops : List Op) (n : Nat) (hn : 0 < n)
    (rank : Nat → Fin n) (policy : Launch) :
    (layout : Layout) → Except String (Plan (system n layout) n)
  | .flat => do
    let steps ← ops.mapM (bindStep (S := .flat n) (linearRoot ops n hn) none)
    return ⟨(Direct.flat n).configure rank policy, steps, types, n, rank⟩
  | .ring count => do
    let m := (Layout.ring count).size n
    if hm : 0 < m then
      let flow := fun dir : Direction => (ringExchange m dir.side).port
      let steps ← ops.mapM (bindStep (S := .ring m) (linearRoot ops m hm) (some flow))
      return ⟨(Direct.ring m n hn).configure rank policy, steps, types, m, rank⟩
    else throw "empty ring"
  | .grid rows cols pr pc => do
    if valid : 0 < rows ∧ 0 < cols then
      let root := gridRoot ops rows cols valid
      let flow := gridPort rows cols pr pc
      let steps ← ops.mapM (bindStep (S := grid rows cols pr pc) root (some flow))
      return ⟨.byPid (grid rows cols pr pc) gridPid gridPid_injective rank policy.windows, steps, types, rows * cols, rank⟩
    else throw "empty grid"

/-- Static checking deliberately leaves %size unresolved. At launch bind
    the system and global protocol once, before choosing any local rank. -/
def bind (p : CheckedProgram) (n : Nat) :
    Except String (Plan (system n p.program.layout) n) := do
  let rank ← p.program.checkLaunch n
  let types ← p.program.siteTypes
  if hn : 0 < n then resolve types p.program.ops.toList n hn rank p.program.policy p.program.layout
  else throw "empty world"

/-- Forget physical routing evidence and keep every original operation,
    including operands, ticket identity, loan ranges and commit decisions. -/
@[expose] def Step.erase {Links Root : Type} : Step Links Root → Op
  | .spawn ticket k arg members => .spawn ticket k arg members
  | .exchange ticket input dir _ => .exchange ticket input dir
  | .world (.join ticket members dest) => .wait ticket members dest
  | .world (.sum site input _) => .reduce site input
  | .world (.broadcast site input _) => .broadcast site input
  | .fieldAdd dest a b => .fieldAdd dest a b
  | .fpField dest a b ty op => .fpField dest a b ty op
  | .reduceMax dest src ty => .reduceMax dest src ty
  | .fpReduce dest src ty => .fpReduce dest src ty
  | .print field => .print field
  | .release field => .release field
  | .memory op => .memory op

/-- The actual labeled partial matching selected by the layout. Even when
    next and prev have identical endpoints they use distinct ring edges. -/
@[expose] def ports (n : Nat) : (layout : Layout) → Option (Direction → Port (system n layout))
  | .flat => none
  | .ring count => some (fun dir => (ringExchange ((Layout.ring count).size n) dir.side).port)
  | .grid rows cols pr pc => some (gridPort rows cols pr pc)

private def selected (flow : Option (Direction → Port S)) : GlobalStep S → Prop
  | .exchange _ _ dir e => flow.map (· dir) = some e
  | _ => True

private theorem erase_one (root : Nat → S.Node) (flow : Option (Direction → Port S))
    {op : Op} {step : GlobalStep S}
    (h : bindStep root flow op = .ok step) : step.erase = op ∧ selected flow step := by
  cases op <;> cases flow <;> simp [bindStep, pure, Except.pure, throw, throwThe] at h <;>
    subst step <;> exact ⟨rfl, by first | exact True.intro | rfl⟩

private theorem erase_many (root : Nat → S.Node) (flow : Option (Direction → Port S))
    (ops : List Op) {steps : List (GlobalStep S)}
    (h : ops.mapM (bindStep root flow) = .ok steps) :
    steps.map Step.erase = ops ∧ ∀ x ∈ steps, selected flow x := by
  induction ops generalizing steps with
  | nil =>
    change Except.ok [] = Except.ok steps at h
    cases h
    simp
  | cons op ops ih =>
    rw [List.mapM_cons] at h
    cases hi : bindStep root flow op with
    | error msg => rw [hi] at h; contradiction
    | ok step =>
      rw [hi] at h
      cases ht : ops.mapM (bindStep root flow) with
      | error msg => rw [ht] at h; contradiction
      | ok tail =>
        rw [ht] at h
        have eq : step :: tail = steps := Except.ok.inj h
        obtain ⟨head, matchHead⟩ := erase_one root flow hi
        obtain ⟨erased, matchTail⟩ := ih ht
        rw [← eq, List.map_cons, head, erased]
        refine ⟨rfl, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact matchHead
        · exact matchTail x hx

private theorem erase_resolve (types : Array ScalarType) (ops : List Op) (hn : 0 < n) (layout : Layout)
    (rank : Nat → Fin n) (policy : Launch)
    (p : Plan (system n layout) n) (ok : resolve types ops n hn rank policy layout = .ok p) :
    p.steps.map Step.erase = ops ∧ ∀ x ∈ p.steps, selected (ports n layout) x := by
  cases layout with
  | flat =>
    unfold resolve at ok
    cases hs : ops.mapM (bindStep (S := .flat n) (linearRoot ops n hn) none) with
    | error => rw [hs] at ok; contradiction
    | ok steps =>
      rw [hs] at ok
      have eq : Plan.mk ((Direct.flat n).configure rank policy) steps types n rank = p := Except.ok.inj ok
      rw [← eq]
      exact erase_many _ _ _ hs
  | ring count =>
    unfold resolve at ok
    dsimp only at ok
    split at ok
    · rename_i hm
      let m := (Layout.ring count).size n
      let flow := fun dir : Direction => (ringExchange m dir.side).port
      cases hs : ops.mapM (bindStep (S := .ring m) (linearRoot ops m hm) (some flow)) with
      | error => rw [hs] at ok; contradiction
      | ok steps =>
        rw [hs] at ok
        have eq : Plan.mk ((Direct.ring m n hn).configure rank policy) steps types m rank = p := Except.ok.inj ok
        rw [← eq]
        exact erase_many _ _ _ hs
    · contradiction
  | grid rows cols pr pc =>
    unfold resolve at ok
    dsimp only at ok
    split at ok
    · rename_i valid
      let root := gridRoot ops rows cols valid
      let flow := gridPort rows cols pr pc
      cases hs : ops.mapM (bindStep (S := FinSystem.grid rows cols pr pc) root (some flow)) with
      | error => rw [hs] at ok; contradiction
      | ok steps =>
        rw [hs] at ok
        have eq : Plan.mk (.byPid (FinSystem.grid rows cols pr pc) gridPid gridPid_injective
          rank policy.windows) steps types (rows * cols) rank = p := Except.ok.inj ok
        rw [← eq]
        exact erase_many _ _ _ hs
    · contradiction

private theorem binding (p : CheckedProgram) (plan : Plan (system n p.program.layout) n)
    (bound : bind p n = .ok plan) :
    plan.steps.map Step.erase = p.program.ops.toList ∧
      ∀ x ∈ plan.steps, selected (ports n p.program.layout) x := by
  unfold bind at bound
  cases h : p.program.checkLaunch n with
  | error => rw [h] at bound; contradiction
  | ok rank =>
    obtain ⟨types, typed⟩ := p.typed
    rw [h] at bound
    change (do
      let types ← p.program.siteTypes
      if hn : 0 < n then resolve types p.program.ops.toList n hn rank p.program.policy p.program.layout
      else throw "empty world") = .ok plan at bound
    rw [typed] at bound
    change (if hn : 0 < n then resolve types p.program.ops.toList n hn rank p.program.policy p.program.layout
      else .error "empty world") = .ok plan at bound
    split at bound
    · rename_i hn
      exact erase_resolve types _ hn _ _ _ plan bound
    · contradiction

theorem erase_bind (p : CheckedProgram) (plan : Plan (system n p.program.layout) n)
    (bound : bind p n = .ok plan) :
    plan.steps.map Step.erase = p.program.ops.toList :=
  (binding p plan bound).1

theorem exchange_bind (p : CheckedProgram) (plan : Plan (system n p.program.layout) n)
    (bound : bind p n = .ok plan) {ticket src dir e}
    (ex : Step.exchange ticket src dir e ∈ plan.steps) :
    (ports n p.program.layout).map (· dir) = some e :=
  (binding p plan bound).2 _ ex

/-- All projected ranks recover the exact checked global instruction
    stream. Agreement alone would allow all ranks to make the same mistake. -/
theorem erase_project (p : CheckedProgram) (plan : Plan (system n p.program.layout) n)
    (bound : bind p n = .ok plan) (r : Fin n) :
    (plan.project r).steps.map Step.erase = p.program.ops.toList := by
  refine Eq.trans ?_ (erase_bind p plan bound)
  simp only [Plan.project, List.map_map]
  apply List.map_congr_left
  intro step _
  cases step with
  | world c => cases c <;> rfl
  | _ => rfl

/-- Every accepted projection replays the checked lifecycle, including
    the unique drain and finalization suffix. This is an abstract trace. -/
theorem accepted_shutdown (p : CheckedProgram) (plan : Plan (system n p.program.layout) n)
    (bound : bind p n = .ok plan) (family : Fin n → Projection)
    (ok : plan.accepts family = true) (r : Fin n) :
    World.trace .cold (.init :: (((family r).steps.map Step.erase).filterMap Op.event? ++
      [.drain, .finalize, .close])) = some .closed := by
  rw [(plan.accepts_iff family).mp ok r, erase_project p plan bound r]
  exact p.shutdown

/-- Machine-readable local protocol before physical storage route selection. -/
def inspect (p : CheckedProgram) (n rank : Nat) : Except String String := do
  let plan ← bind p n
  if h : rank < n then
    let q := plan.project ⟨rank, h⟩
    return (Lean.Json.mkObj [("size", Lean.toJson n), ("rank", Lean.toJson rank),
      ("nodes", Lean.toJson (p.program.layout.size n)), ("projection", Lean.toJson q)]).pretty 100
  else throw s!"rank {rank} outside MPI world of size {n}"

end LLVOS.Protocol
