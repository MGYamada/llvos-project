module

public import LLVOS.Protocol.Replay

@[expose] public section

/-! Verify the pairwise transport independently of the reference values.
    Rank-local request indices include receives before sends. Only the
    logical pair, stage and wire information are shared by the endpoints. -/

namespace LLVOS.Protocol.Native

/-- The index of a request is local to one side, so compare it with the
    projected stage order separately from the peer-to-peer header. -/
structure PairHeader where
  step : Nat
  dest : Nat
  stride : Nat
  left : Nat
  right : Nat
  tag : Nat
  count : Nat
  ty : ScalarType
  deriving DecidableEq, Repr

structure PairPacket where
  header : PairHeader
  bits : UInt64
  deriving DecidableEq, Repr

def pairType? : Nat → Option ScalarType
  | 0 => some .i64
  | 1 => some .f32
  | 2 => some .f64
  | _ => none

def pairPosted (t : Trace) (peer : Nat) : List PairHeader :=
  t.toList.filterMap fun e => do
    guard (e.kind == "fp-irecv")
    let [stride, x, y, rank, tag, count, code, _] := e.args.toList | none
    guard (rank == peer)
    return ⟨e.step, e.handle, stride, x, y, tag, count, ← pairType? code⟩

def allPairPackets (kind : String) (t : Trace) : List (Nat × PairPacket) :=
  t.toList.filterMap fun e => do
    guard (e.kind == kind)
    let [stride, x, y, rank, tag, count, code, _, bits] := e.args.toList | none
    return (rank, ⟨⟨e.step, e.handle, stride, x, y, tag, count, ← pairType? code⟩, bits.toUInt64⟩)

def pairPackets (kind : String) (t : Trace) (peer : Nat) : List PairPacket :=
  (allPairPackets kind t).filterMap fun (rank, p) => if rank == peer then some p else none

def pairSent := pairPackets "fp-isend"
def pairCompleted := pairPackets "fp-received"

/-- Remove only data words. Retain the actual peer, tag and count from
    completion status and the request index at both post and receipt. -/
def observedStages (t : Trace) : Trace :=
  t.filterMap fun e => match e.kind with
    | "max-begin" | "fp-stage" | "fp-completed" | "fp-irecv" => some e
    | "fp-isend" | "fp-received" | "fp-term" => some { e with args := e.args.pop }
    | "fp-add" | "max-pair" => some { e with args := e.args.pop.pop.pop }
    | _ => none

/-- The control sequence is computed solely from the projected rows,
    including a stage marker for an idle rank and no wait for zero posts. -/
def projectedStages (q : Projection) (rank : Nat) : Trace := Id.run do
  let mut out := #[]
  for op in q.steps, i in [:q.steps.length] do
    let (dest, src, ty, isMax) ← match op with
      | .fpReduce d s t => pure (d, s, t, false)
      | .reduceMax d s t => pure (d, s, t, true)
      | _ => continue
    if isMax then out := out.push ⟨"max-begin", i, dest, #[src, ty.code]⟩
    for pid in q.pids.mergeSort do
      out := out.push ⟨"fp-term", i, dest, #[src, pid]⟩
    for pairs in q.rounds, k in [:q.rounds.size] do
      let stride := 2 ^ k
      let adds := pairs.filter (·.leftRank == rank)
      let recv := adds.filter (·.rightRank != rank)
      let send := pairs.filter (·.leftRank != rank)
      out := out.push ⟨"fp-stage", i, dest,
        #[src, ty.code, stride, recv.size, send.size, adds.size - recv.size]⟩
      let mut receipts := #[]
      for p in recv, j in [:recv.size] do
        let args := #[stride, p.left, p.right, p.rightRank, 4, 1, ty.code, j]
        out := out.push ⟨"fp-irecv", i, dest, args⟩
        receipts := receipts.push ⟨"fp-received", i, dest, args⟩
      for p in send, j in [:send.size] do
        out := out.push ⟨"fp-isend", i, dest,
          #[stride, p.left, p.right, p.leftRank, 4, 1, ty.code, recv.size + j]⟩
      if recv.size + send.size != 0 then
        out := out.push ⟨"fp-completed", i, dest, #[stride, recv.size + send.size]⟩
        out := out ++ receipts
      for p in adds do
        out := out.push ⟨if isMax then "max-pair" else "fp-add", i, dest, #[stride, p.left, p.right]⟩
  return out

end LLVOS.Protocol.Native
