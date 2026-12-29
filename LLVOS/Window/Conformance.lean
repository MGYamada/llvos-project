module

public import LLVOS.Window.Trace

@[expose] public section

/-! Relate the observed MPI events to the existing per-rank projections
    independently of the source interpreter and the ordered replay loop. -/

namespace LLVOS.Window.Native

open Memory
variable {S : FinSystem} {n : Nat} {d : Protocol.Direct S n} {ops : Array Op}

/-- The MPI count is bounded even for a large fragment. -/
def chunks (offset count : Nat) : List (Nat × Nat) :=
  if count = 0 then []
  else if count ≤ chunkWords then [(offset, count)]
  else (offset, chunkWords) :: chunks (offset + chunkWords) (count - chunkWords)
termination_by count
decreasing_by unfold chunkWords at *; omega

theorem chunks_cover (offset count : Nat) :
    ((chunks offset count).flatMap fun p => List.range' p.1 p.2) = List.range' offset count := by
  fun_induction chunks
  · simp
  · simp
  · next start len _ bound ih =>
      rw [List.flatMap_cons, ih, List.range'_append_1, Nat.add_sub_of_le (by omega)]

theorem chunks_bound (offset count : Nat) :
    ∀ p ∈ chunks offset count, 0 < p.2 ∧ p.2 ≤ chunkWords := by
  fun_induction chunks
  · simp
  · simp_all; omega
  · simp_all [chunkWords]; assumption

/-- Collective identity, abstracting from the per-rank exposure, local
    fragment count and shared-domain leader. Replay checks those separately. -/
def signals (trace : Trace) : List Event :=
  trace.toList.filterMap fun e =>
    match e.kind with
    | "create" | "sync" | "barrier" | "free" => some { e with args := #[] }
    | "fence-open" | "fence-close" => some e
    | "ack" => some { e with args := e.args.extract 1 2 }
    | _ => none

def expandCall (c : Call) : List Event :=
  let event := fun kind args => Event.mk kind c.step c.resource args
  match c.phase with
  | .expose => [event "create" #[]]
  | .release => [event "free" #[]]
  | .syncDomain => [event "sync" #[], event "barrier" #[], event "sync" #[]]
  | .acknowledge count => [event "ack" #[count]]
  | .fenced owner offset words =>
    (chunks offset words).flatMap fun (start, len) =>
      [event "fence-open" #[owner, start, len], event "fence-close" #[owner, start, len]]

/-- Endpoints compare the same header and the following exact payload.
    The peer and direction are fixed by the chosen channel. -/
def packets (trace : Trace) (kind : String) (peer : Fin n) : List (Event × Event) :=
  let xs := trace.toList
  (xs.zip xs.tail).filterMap fun (e, data) => do
    guard (e.kind == kind && e.args[0]? == some peer.val)
    return (⟨"packet", e.step, e.handle, e.args.extract 1 e.args.size⟩, data)

def headers (x : Transfer n) : List Event :=
  let packet := fun tag count offset span =>
    Event.mk "packet" x.step x.handle #[tag, count, x.owner.val, offset, span]
  if x.right.group?.isSome then [packet 2 x.contributionWords x.offset x.count]
  else (chunks x.offset x.count).map fun (offset, len) => packet 1 len offset len

/-- Actual active endpoints of local, shared and RMA operations. Fences
    carry absolute offsets. The complete trace also checks each relative
    displacement, query extent and the captured data after completion. -/
def accesses (trace : Trace) : List Event :=
  trace.toList.filterMap fun e =>
    match e.kind with
    | "query" => some { e with args := #[] }
    | "get" | "put" => some { e with args := e.args.eraseIdxIfInBounds 1 }
    | "load" | "store" => some e
    | "local-add" => some { e with args := e.args.extract 0 2 }
    | _ => none

def active (r : Fin n) (x : Transfer n) : List Event :=
  let event := fun kind args => Event.mk kind x.step x.handle args
  let mem := event (if x.right = .read then "load" else "store") #[x.owner.val, x.offset, x.count]
  if r != x.participant then [] else
  match x.route with
  | .localView =>
    if x.right.group?.isSome then [event "local-add" #[x.offset, x.count]] else [mem]
  | .importedMapping => [event "query" #[], mem]
  | .mpiWindow =>
    (chunks x.offset x.count).map fun (_, len) =>
      event (if x.right = .read then "get" else "put") #[x.owner.val, len]
  | .messages | .stagedMessages => []

def acknowledgement (o : Obligation) : Option Event :=
  match o.call.phase with
  | .acknowledge k => some ⟨"ack", o.call.step, o.call.resource, #[o.amount, k]⟩
  | _ => none

/-- Check the channel payloads against one another, then check their
    headers against the sender's typed projection. -/
structure Aligned (s : Schedule d ops) (actual : Fin n → Trace) : Prop where
  controls : ∀ r, signals (actual r) = ((s.project r).controls.map Obligation.call).flatMap expandCall
  acks : ∀ r, ((actual r).toList.filter (·.kind == "ack")) =
    (s.controls r).filterMap acknowledgement
  endpoints : ∀ r, accesses (actual r) = (s.project r).transfers.flatMap (active r)
  fifo : ∀ a b, packets (actual a) "send" b = packets (actual b) "recv" a
  sent : ∀ a b, (packets (actual a) "send" b).map Prod.fst =
    if a = b then [] else (Transfer.outgoing (s.project a).transfers b).flatMap headers

def checkAlignment (s : Schedule d ops) (actual : Fin n → Trace) :
    Except String (PLift (Aligned s actual)) := do
  let ranks := List.finRange n
  if ctl : ∀ r ∈ ranks, signals (actual r) =
      ((s.project r).controls.map Obligation.call).flatMap expandCall ∧
      ((actual r).toList.filter (·.kind == "ack")) = (s.controls r).filterMap acknowledgement then
    if paths : ∀ r ∈ ranks, accesses (actual r) = (s.project r).transfers.flatMap (active r) then
      if wire : ∀ a ∈ ranks, ∀ b ∈ ranks,
          packets (actual a) "send" b = packets (actual b) "recv" a ∧
          (packets (actual a) "send" b).map Prod.fst =
            if a = b then [] else (Transfer.outgoing (s.project a).transfers b).flatMap headers then
        return ⟨⟨fun r => (ctl r (List.mem_finRange r)).1,
          fun r => (ctl r (List.mem_finRange r)).2, fun r => paths r (List.mem_finRange r),
          fun a b => (wire a (List.mem_finRange a) b (List.mem_finRange b)).1,
          fun a b => (wire a (List.mem_finRange a) b (List.mem_finRange b)).2⟩⟩
      else throw "message payloads or packet headers disagree with the projected channels"
    else throw "active accesses disagree with the projected transfers"
  else throw "collective operations disagree with the projected rounds"

variable {s : Schedule d ops} {actual : Fin n → Trace}

theorem Aligned.agreement (h : Aligned s actual) (r : Fin n) :
    signals (actual r) = (s.rounds.map Round.call).flatMap expandCall := by
  rw [h.controls, Schedule.project]
  exact congrArg (List.flatMap expandCall) (s.agreement r)

theorem Aligned.receive (h : Aligned s actual) (a b : Fin n) (ne : a ≠ b) :
    (packets (actual b) "recv" a).map Prod.fst =
      (Transfer.incoming (s.project b).transfers a).flatMap headers := by
  rw [← h.fifo, h.sent, ite_eq_right ne]
  exact congrArg (List.flatMap headers) (s.fifo a b ne)

/-- Every distributed epoch has an observed acknowledgement at every
    rank. Its recorded local fragment counts sum to the returned total. -/
theorem Aligned.acknowledged (h : Aligned s actual) {x : Round n} (hx : x ∈ s.rounds)
    {k : Nat} (phase : x.call.phase = .acknowledge k) :
    ∃ counts : Fin n → Nat,
      (∀ r, Event.mk "ack" x.call.step x.call.resource #[counts r, k] ∈ (actual r).toList) ∧
      (((FinSystem.Enumeration.fin n).list ()).map counts).sum = k := by
  refine ⟨fun r => (x.project r).amount, ?_, x.acknowledged phase⟩
  intro r
  have sub : (s.controls r).filterMap acknowledgement ⊆ (actual r).toList := by
    rw [← h.acks r]
    exact (List.filter_sublist ..).subset
  apply sub
  apply List.mem_filterMap.mpr
  exact ⟨x.project r, List.mem_map.mpr ⟨x, hx, rfl⟩, by simp [acknowledgement, Round.project, phase]⟩

end LLVOS.Window.Native
