module

public import LLVOS.Protocol.Replay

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
  | memory (id code : Nat)
  deriving DecidableEq, Repr

def signature (m : Nat) : Obligation → Call
  | .world (.join ticket members dest) => .join ticket (members.count m) (if dest.isNone then 1 else 0)
  | .world (.sum site input root) => .reduce site input root
  | .memory op => .memory (memoryKey op).1 (memoryKey op).2

def calls (t : Trace) : List Call :=
  t.toList.filterMap fun e =>
    match e.kind, e.args.toList with
    | "join", [count, discard, _, _] => some (.join e.handle count discard)
    | "reduce", [input, root, 1, _] => some (.reduce e.handle input root)
    | "memory", [code] => some (.memory e.handle code)
    | _, _ => none

structure Header where
  issued : Nat
  message : Message
  destination : Nat
  tag : Nat
  count : Nat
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

/-- The source is logical. The physical peer comes from the MPI call. -/
def sent (t : Trace) (peer : Nat) : List Packet :=
  t.toList.filterMap fun e => do
    guard (e.kind == "isend")
    let [src, dir, x, y, rank, tag, count, value] := e.args.toList | none
    guard (rank == peer)
    return ⟨⟨e.step, ⟨e.handle, src, ← direction? dir, x⟩, y, tag, count⟩, value.toUInt64⟩

def posted (t : Trace) (peer : Nat) : List Header :=
  t.toList.filterMap fun e => do
    guard (e.kind == "irecv")
    let [src, dir, x, y, rank, tag, count] := e.args.toList | none
    guard (rank == peer)
    return ⟨e.step, ⟨e.handle, src, ← direction? dir, x⟩, y, tag, count⟩

/-- Here rank, tag and count come from MPI_Status after completion. -/
def completed (t : Trace) (peer : Nat) : List Packet :=
  t.toList.filterMap fun e => do
    guard (e.kind == "received")
    let [src, dir, x, y, rank, tag, count, value, issued] := e.args.toList | none
    guard (rank == peer)
    return ⟨⟨issued, ⟨e.handle, src, ← direction? dir, x⟩, y, tag, count⟩, value.toUInt64⟩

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
      return ⟨⟨fun r => ctl r (List.mem_finRange r), fun a b => (pair a b).1,
        fun a b => (pair a b).2.1, fun a b => (pair a b).2.2.1, fun a b => (pair a b).2.2.2⟩⟩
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

end LLVOS.Protocol.Native
