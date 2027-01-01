module

public import LLVOS.Protocol.PairwiseReplay

@[expose] public section

/-! Physical peer queues and World synchronization, recovered solely from
    observed records. Posting order determines the FIFO. The application
    may consume two completed exchanges in the opposite order. -/

namespace LLVOS.Protocol.Native

variable {S : FinSystem} {n : Nat}

/-- Project a global obligation to its observable adapter signature. -/
inductive Call where
  | join (ticket count discard : Nat)
  | reduce (site input root : Nat)
  | broadcast (site input root : Nat)
  | memory (id code : Nat)
  deriving DecidableEq, Repr

def signature (m : Nat) : Obligation → Call
  | .world (.join ticket members dest) => .join ticket (members.count m) (if dest.isNone then 1 else 0)
  | .world (.sum site input root) => .reduce site input root
  | .world (.broadcast site input root) => .broadcast site input root
  | .memory op => .memory (memoryKey op).1 (memoryKey op).2

def calls (t : Trace) : List Call :=
  t.toList.filterMap fun e =>
    match e.kind, e.args.toList with
    | "join", [count, discard, _, _] => some (.join e.handle count discard)
    | "reduce", [input, root, 1, _] => some (.reduce e.handle input root)
    | "broadcast", [input, root, _, _] => some (.broadcast e.handle input root)
    | "memory", [code] => some (.memory e.handle code)
    | _, _ => none

structure Header where
  issued : Nat
  message : Message
  destination : Nat
  tag : Nat
  count : Nat
  ty : ScalarType
  deriving DecidableEq, Repr

structure Packet where
  header : Header
  value : UInt64
  deriving DecidableEq, Repr

def direction? : Nat → Option Direction
  | 0 => some .next
  | 1 => some .prev
  | 2 => some .north
  | 3 => some .south
  | 4 => some .west
  | 5 => some .east
  | _ => none

/-- Only the original integer exchange omits the type suffix. -/
def exchangeType? : List Nat → Option ScalarType
  | [] => some .i64
  | [0] => none
  | [code] => pairType? code
  | _ => none

/-- Compare types against the checked sites even if both endpoints
    recorded the same wrong type. Values must fit the actual wire width
    before they can be interpreted as unsigned words. -/
def wireFits (q : Projection) (e : Record) : Bool := Id.run do
  let some ty := q.types[e.handle]? | return false
  let fits := fun (v : Nat) => decide (v < 2 ^ (8 * ty.bytes))
  let typed := fun (src : Nat) tail => q.types[src]? == some ty && exchangeType? tail == some ty
  return match e.kind, e.args.toList with
  | "exchange", src :: _ :: _ :: tail
  | "irecv", src :: _ :: _ :: _ :: _ :: 0 :: 1 :: tail => typed src tail
  | "isend", src :: _ :: _ :: _ :: _ :: 0 :: 1 :: v :: tail
  | "received", src :: _ :: _ :: _ :: _ :: 0 :: 1 :: v :: _ :: tail =>
    typed src tail && fits v
  | "copy", [src, _, _, _, v] => q.types[src]? == some ty && fits v
  | "published", [_, v] | "root", [_, v] => fits v
  | "fp-term", [src, _, v] => q.types[src]? == some ty && fits v
  | "fp-isend", [_, _, _, _, 4, 1, code, _, v]
  | "fp-received", [_, _, _, _, 4, 1, code, _, v] =>
    pairType? code == some ty && fits v
  | "fp-irecv", [_, _, _, _, 4, 1, code, _] => pairType? code == some ty
  | "max-pair", [_, _, _, x, y, z] => fits x && fits y && fits z
  | "fp-add", [_, _, _, x, y, z] => ty.isFloat && fits x && fits y && fits z
  | "exchange", _ | "irecv", _ | "isend", _ | "received", _ | "copy", _
  | "published", _ | "root", _ | "fp-term", _ | "fp-add", _ | "max-pair", _
  | "fp-irecv", _ | "fp-isend", _ | "fp-received", _ => false
  | _, _ => true

/-- Include exchanges with no remote posts, in particular on idle ranks. -/
def exchangeMarkers (q : Projection) : Trace := Id.run do
  let mut out : Trace := #[]
  for op in q.steps, i in [:q.steps.length] do
    if let .exchange ticket src dir rows := op then
      let args := #[src, dir.code, rows.length]
      let ty := q.ty src
      out := out.push ⟨"exchange", i, ticket, if ty == .i64 then args else args.push ty.code⟩
  return out

/-- The source is logical. The physical peer comes from the MPI call. -/
def sent (t : Trace) (peer : Nat) : List Packet :=
  t.toList.filterMap fun e => do
    guard (e.kind == "isend")
    let src :: dir :: x :: y :: rank :: tag :: count :: value :: tail := e.args.toList | none
    guard (rank == peer)
    return ⟨⟨e.step, ⟨e.handle, src, ← direction? dir, x⟩, y, tag, count, ← exchangeType? tail⟩,
      value.toUInt64⟩

def posted (t : Trace) (peer : Nat) : List Header :=
  t.toList.filterMap fun e => do
    guard (e.kind == "irecv")
    let src :: dir :: x :: y :: rank :: tag :: count :: tail := e.args.toList | none
    guard (rank == peer)
    return ⟨e.step, ⟨e.handle, src, ← direction? dir, x⟩, y, tag, count, ← exchangeType? tail⟩

/-- Here rank, tag and count come from MPI_Status after completion. -/
def completed (t : Trace) (peer : Nat) : List Packet :=
  t.toList.filterMap fun e => do
    guard (e.kind == "received")
    let src :: dir :: x :: y :: rank :: tag :: count :: value :: issued :: tail := e.args.toList | none
    guard (rank == peer)
    return ⟨⟨issued, ⟨e.handle, src, ← direction? dir, x⟩, y, tag, count, ← exchangeType? tail⟩,
      value.toUInt64⟩

/-- Stable sorting restores the order of issue across tickets and
    preserves request order within a ticket. -/
def byIssue (x y : Packet) : Bool := x.header.issued ≤ y.header.issued

def sendQueue (t : Trace) (peer : Nat) := (sent t peer).map (·.header.message)
def recvQueue (t : Trace) (peer : Nat) := (posted t peer).map (·.message)

structure Aligned (plan : Plan S n) (actual : Fin n → Trace) : Prop where
  controls : ∀ r, calls (actual r) =
    (plan.project r).obligations.map (signature (S.nodes.list ()).length)
  sends : ∀ a b : Fin n, sendQueue (actual a) b.val = (plan.project a).queue .sends b.val
  receives : ∀ a b : Fin n, recvQueue (actual b) a.val = (plan.project b).queue .receives a.val
  headers : ∀ a b : Fin n, (sent (actual a) b.val).map Packet.header = posted (actual b) a.val
  payloads : ∀ a b : Fin n, sent (actual a) b.val = (completed (actual b) a.val).mergeSort byIssue
  widths : ∀ r, (actual r).all (wireFits (plan.project r)) = true
  exchanges : ∀ r, (actual r).filter (·.kind == "exchange") = exchangeMarkers (plan.project r)
  stages : ∀ r, observedStages (actual r) = projectedStages (plan.project r) r.val
  fpHeaders : ∀ a b : Fin n,
    (pairSent (actual a) b.val).map PairPacket.header = pairPosted (actual b) a.val
  fpDelivery : ∀ a b : Fin n, pairSent (actual a) b.val = pairCompleted (actual b) a.val

def checkAlignment (plan : Plan S n) (actual : Fin n → Trace) :
    Except String (PLift (Aligned plan actual)) := do
  let rs := List.finRange n
  if ctl : ∀ r ∈ rs, calls (actual r) =
      (plan.project r).obligations.map (signature (S.nodes.list ()).length) then
    if pairs : ∀ a ∈ rs, ∀ b ∈ rs,
        sendQueue (actual a) b.val = (plan.project a).queue .sends b.val ∧
        recvQueue (actual b) a.val = (plan.project b).queue .receives a.val ∧
        (sent (actual a) b.val).map Packet.header = posted (actual b) a.val ∧
        sent (actual a) b.val = (completed (actual b) a.val).mergeSort byIssue then
      have pair := fun (a b : Fin n) => pairs a (List.mem_finRange a) b (List.mem_finRange b)
      if wire : ∀ r ∈ rs, (actual r).all (wireFits (plan.project r)) = true ∧
          (actual r).filter (·.kind == "exchange") = exchangeMarkers (plan.project r) ∧
          observedStages (actual r) = projectedStages (plan.project r) r.val then
        if fp : ∀ a ∈ rs, ∀ b ∈ rs,
            (pairSent (actual a) b.val).map PairPacket.header = pairPosted (actual b) a.val ∧
            pairSent (actual a) b.val = pairCompleted (actual b) a.val then
          have rank := fun (r : Fin n) => wire r (List.mem_finRange r)
          have link := fun (a b : Fin n) => fp a (List.mem_finRange a) b (List.mem_finRange b)
          return ⟨⟨fun r => ctl r (List.mem_finRange r), fun a b => (pair a b).1,
            fun a b => (pair a b).2.1, fun a b => (pair a b).2.2.1, fun a b => (pair a b).2.2.2,
            fun r => (rank r).1, fun r => (rank r).2.1, fun r => (rank r).2.2,
            fun a b => (link a b).1, fun a b => (link a b).2⟩⟩
        else throw "pairwise reduction posts, statuses or payloads disagree between peers"
      else throw "scalar widths, exchange markers or pairwise reduction stages disagree with the projection"
    else throw "exchange posts, statuses or payloads disagree with the projected channels"
  else throw "World calls or memory operations disagree with the projected order"

variable {plan : Plan S n} {actual : Fin n → Trace}

theorem Aligned.fifo (h : Aligned plan actual) (a b : Fin n) (ne : a ≠ b) :
    sendQueue (actual a) b.val = recvQueue (actual b) a.val := by
  rw [h.sends, h.receives, plan.fifo a b ne]

theorem Aligned.agreement (h : Aligned plan actual) (a b : Fin n) :
    calls (actual a) = calls (actual b) := by
  rw [h.controls, h.controls, plan.agreement a b]

theorem Aligned.delivery (h : Aligned plan actual) (a b : Fin n) :
    (completed (actual b) a.val).Perm (sent (actual a) b.val) := by
  rw [h.payloads]
  exact (List.mergeSort_perm _ _).symm

theorem Aligned.statuses (h : Aligned plan actual) (a b : Fin n) :
    ((completed (actual b) a.val).mergeSort byIssue).map Packet.header = posted (actual b) a.val := by
  rw [← h.payloads, h.headers]

/-- Each reduction finishes the current stage before posting another.
    Status order therefore matches post order without sorting by issue. -/
theorem Aligned.fpStatuses (h : Aligned plan actual) (a b : Fin n) :
    (pairCompleted (actual b) a.val).map PairPacket.header = pairPosted (actual b) a.val := by
  rw [← h.fpDelivery, h.fpHeaders]

theorem Aligned.wireFits (h : Aligned plan actual) (r : Fin n) {e : Record}
    (seen : e ∈ actual r) : wireFits (plan.project r) e = true :=
  Array.all_eq_true_iff_forall_mem.mp (h.widths r) e seen

/-- A completed pairwise receive must fit the width of its result site. -/
theorem Aligned.fpReceiveFits (h : Aligned plan actual) (r : Fin n)
    {step dest stride left right peer code slot bits : Nat}
    (seen : ⟨"fp-received", step, dest, #[stride, left, right, peer, 4, 1, code, slot, bits]⟩ ∈ actual r) :
    ∃ ty, (plan.project r).types[dest]? = some ty ∧ pairType? code = some ty ∧
      bits < 2 ^ (8 * ty.bytes) := by
  have ok := h.wireFits r seen
  cases ty : (plan.project r).types[dest]? with
  | none => simp [Native.wireFits, ty] at ok
  | some t =>
    refine ⟨t, rfl, ?_⟩
    simpa [Native.wireFits, ty] using ok

/-- A completed exchange must fit the type of both checked sites, even
    for simultaneous exchanges that share a tag but use different widths. -/
theorem Aligned.exchangeReceiveFits (h : Aligned plan actual) (r : Fin n)
    {step ticket src dir x y peer bits issued : Nat} {tail : List Nat}
    (seen : ⟨"received", step, ticket,
      (src :: dir :: x :: y :: peer :: 0 :: 1 :: bits :: issued :: tail).toArray⟩ ∈ actual r) :
    ∃ ty, (plan.project r).types[ticket]? = some ty ∧ (plan.project r).types[src]? = some ty ∧
      exchangeType? tail = some ty ∧ bits < 2 ^ (8 * ty.bytes) := by
  have ok := h.wireFits r seen
  cases ty : (plan.project r).types[ticket]? with
  | none => simp [Native.wireFits, ty] at ok
  | some t =>
    refine ⟨t, rfl, ?_⟩
    simpa [Native.wireFits, ty, and_assoc] using ok

end LLVOS.Protocol.Native
