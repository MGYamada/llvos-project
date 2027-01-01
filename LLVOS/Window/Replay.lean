module

public import LLVOS.Window.Trace
public import LLVOS.Window.Conformance
public import LLVOS.Reference

public section

/-! Lower the certified, fragment-level window schedule to the observations
    required of the native CPU adapter. Payloads and initial values come
    from the independent sequential interpreter, never from the trace. -/

namespace LLVOS.Window.Native

open Memory

variable {S : FinSystem} {n : Nat} {d : Protocol.Direct S n} {ops : Array Op}

private structure Index (d : Protocol.Direct S n) where
  windows : Std.HashMap Nat (Batch d)
  moves : Array (Array (Transfer n))
  controls : Array (Array (Round n))
  starts : Std.HashMap (Nat × Nat × Nat) Nat
  exposed : Std.HashMap (Nat × Nat) Nat

private def index (s : Schedule d ops) : Except String (Index d) := do
  let mut windows := ∅
  let mut starts := ∅
  let mut exposed := ∅
  for b in s.batches do
    if windows.contains b.id then throw s!"duplicate window {b.id}"
    windows := windows.insert b.id b
    let mut i := b.window.view.first
    for row in b.plan.rows do
      let r := row.shard.device
      let offset := row.shard.bytes.start / 8
      starts := starts.insert (b.id, r, offset) i
      if row.backend == .mpiWindow && !exposed.contains (b.id, r) then
        exposed := exposed.insert (b.id, r) offset
      i := i + row.shard.bytes.length / 8
  let mut moves := Array.replicate ops.size #[]
  let mut controls := Array.replicate ops.size #[]
  for x in s.transfers do
    moves := moves.modify x.step (·.push x)
  for x in s.rounds do
    controls := controls.modify x.call.step (·.push x)
  return ⟨windows, moves, controls, starts, exposed⟩

private def Index.batch (ix : Index d) (id : Nat) : Except String (Batch d) := do
  let some b := ix.windows[id]? | throw s!"unknown window {id}"
  return b

private def Index.start (ix : Index d) (x : Transfer n) : Except String Nat := do
  let some i := ix.starts[(x.handle, x.owner.val, x.offset)]? | throw "unknown owner span"
  return i

private def data (x : Transfer n) (values : Array Nat) : Event :=
  ⟨"data", x.step, x.handle, values⟩

private def packet (events : Trace) (x : Transfer n) (r : Fin n)
    (tag offset span : Nat) (words : Array Nat) : Trace :=
  let sending := r == x.source
  let peer := if sending then x.target else x.source
  let call := if sending then "send" else "recv"
  (events.push ⟨call, x.step, x.handle, #[peer.val, tag, words.size, x.owner.val, offset, span]⟩).push
    (data x words)

private def control (ix : Index d) (r : Fin n) (domains : Array Nat)
    (o : Obligation) (events : Trace) : Except String Trace := do
  let i := o.call.step
  let id := o.call.resource
  match o.call.phase with
  | .expose =>
    let base := ix.exposed.getD (id, r.val) 0
    return events.push ⟨"create", i, id, #[base, o.amount * 8, 8]⟩
  | .release => return events.push ⟨"free", i, id, #[]⟩
  | .syncDomain =>
    let some leader := domains[r.val]? | throw "missing shared domain"
    return events ++ #[⟨"sync", i, id, #[]⟩, ⟨"barrier", i, id, #[leader]⟩, ⟨"sync", i, id, #[]⟩]
  | .acknowledge k => return events.push ⟨"ack", i, id, #[o.amount, k]⟩
  | .fenced .. => throw "unexpected unmatched fenced span"

private def sharedIndex (domains : Array Nat) (r owner : Fin n) : Except String Nat := do
  let some leader := domains[r.val]? | throw "missing shared domain"
  unless domains[owner.val]? == some leader do throw "cross-domain shared access"
  -- MPI_Comm_split_type uses the World rank as its ordering key.
  return ((domains.extract 0 owner.val).filter (· == leader)).size

private def words (prior : Array UInt64) (write : Option UInt64) (start count : Nat) :
    Except String (Array Nat) := do
  if let some k := write then return Array.replicate count k.toNat
  unless start + count ≤ prior.size do throw "read outside reference allocation"
  return (prior.extract start (start + count)).map UInt64.toNat

/-- Remote Get/Put are issued at the borrower, between World fences.
    Shared mappings have a single active endpoint. Message endpoints both
    observe the payload, with opposite directions and a matching tag. -/
private def ordinary (ix : Index d) (r : Fin n) (domains : Array Nat) (x : Transfer n)
    (prior : Array UInt64) (write : Option UInt64) (events : Trace) : Except String Trace := do
  let user := r == x.participant
  let owner := x.owner.val
  let start ← ix.start x
  let mut out := events
  match x.route with
  | .localView | .importedMapping =>
    unless user do return out
    if x.route == .importedMapping then
      let localRank ← sharedIndex domains r x.owner
      let b ← ix.batch x.handle
      let ss := Storage.shards d.placement.toHom b.window.view.total
      let bytes := capacity (ss.filter (·.device == owner))
      out := out.push ⟨"query", x.step, x.handle, #[localRank, bytes, 8]⟩
    let kind := if write.isSome then "store" else "load"
    out := out.push ⟨kind, x.step, x.handle, #[owner, x.offset, x.count]⟩
    return out.push (data x (← words prior write start x.count))
  | .mpiWindow | .messages =>
    let isRma := x.route == .mpiWindow
    if !isRma && !user && r != x.owner then return out
    for pos in [0:x.count:chunkWords] do
      let len := min chunkWords (x.count - pos)
      let offset := x.offset + pos
      if isRma then
        out := out.push ⟨"fence-open", x.step, x.handle, #[owner, offset, len]⟩
        if user then
          let some base := ix.exposed[(x.handle, owner)]? | throw "missing RMA exposure"
          unless base ≤ offset do throw "negative RMA displacement"
          let kind := if write.isSome then "put" else "get"
          out := out.push ⟨kind, x.step, x.handle, #[owner, offset - base, len]⟩
        out := out.push ⟨"fence-close", x.step, x.handle, #[owner, offset, len]⟩
        if user then out := out.push (data x (← words prior write (start + pos) len))
      else
        out := packet out x r 1 offset len (← words prior write (start + pos) len)
    return out
  | .stagedMessages => throw "unsupported CPU backend"

private abbrev Partials := Std.HashMap (Nat × Nat) UInt64

private def issue (b : Batch d) (inputs : Reference.WindowInputs) (i : Nat) (r : Fin n)
    (field : Bool) (partials : Partials) (events : Trace) : Except String (Partials × Trace) := do
  let localPids := b.window.user.localPids d r
  let mut out := events.push ⟨"add", i, b.id, #[if field then 1 else 0, localPids.length]⟩
  let mut deltas := partials
  for fromRank in b.plan.ranks do
    let key := (b.id, fromRank.val)
    let mut delta := deltas.getD key 0
    for pid in b.window.user.localPids d fromRank do
      let some value := inputs.snapshots[(i, pid)]? | throw s!"missing snapshot at {i} for PID {pid}"
      delta := delta + value
      if r == fromRank then out := out.push ⟨"snapshot", i, b.id, #[pid, value.toNat, delta.toNat]⟩
    deltas := deltas.insert key delta
  return (deltas, out)

@[expose] def leaves (inputs : Reference.WindowInputs) (sites pids : List Nat) : Array UInt64 :=
  ((requests sites pids).map fun key => inputs.snapshots.getD key 0).toArray

/-- The order is fixed by the source, before placement. Never treat a
    permutation of floating-point inputs as a proof of equal results. -/
@[expose] def orderedDelta (inputs : Reference.WindowInputs) (b : Batch d) : UInt64 :=
  (Butterfly.reduce (FieldOp.add.eval b.window.view.ty)
    (leaves inputs b.sites (b.window.user.pids d))).getD 0

/-- Integer transfers contain a partial. Floating transfers contain every
    leaf, with the raw-word checksum used only for delivery accounting. -/
private def commit (ix : Index d) (r : Fin n) (moves : Array (Transfer n))
    (inputs : Reference.WindowInputs) (partials : Partials)
    (prior : Array UInt64) (events : Trace) : Except String Trace := do
  let mut current := prior
  let mut out := events
  let mut sum : UInt64 := 0
  for x in moves do
    if r != x.source && r != x.target then continue
    unless x.right.group?.isSome && x.target == x.owner do throw "non-additive commit transfer"
    let delta := partials.getD (x.handle, x.source.val) 0
    let b ← ix.batch x.handle
    let ty := b.window.view.ty
    let payload := if ty.isFloat then
        (leaves inputs b.sites (x.users.localPids d x.source)).map UInt64.toNat
      else #[delta.toNat]
    if x.source == x.target then
      out := out.push ⟨"local-add", x.step, x.handle, #[x.offset, x.count, delta.toNat]⟩
      if ty.isFloat then out := out.push (data x payload)
    else
      out := packet out x r 2 x.offset x.count payload
    if r == x.target then
      if !ty.isFloat then sum := sum + delta
      if b.plan.ranks.getLast? == some x.source then
        if ty.isFloat then sum := orderedDelta inputs b
        let start ← ix.start x
        for j in [:x.count] do
          let some old := current[start+j]? | throw "commit outside reference allocation"
          let value := Reference.applyDelta ty b.sites.isEmpty old sum
          current := current.set! (start+j) value
          out := out.push ⟨"apply", x.step, x.handle,
            #[x.region, x.offset+j, old.toNat, sum.toNat, value.toNat]⟩
        sum := 0
  return out

/-- Check the owner's final bytes for an exclusive write, even when the
    borrower never reads the result back. The slice can span many owners. -/
private def stored (b : Batch d) (r : Fin n) (prior : Array UInt64) (events : Trace) :
    Except String Trace := do
  let mut out := events
  let mut start := b.window.view.first
  for row in b.plan.rows do
    let len := row.shard.bytes.length / 8
    if row.shard.device == r.val then
      out := out.push ⟨"stored", b.closed, b.id,
        #[b.window.view.region, row.shard.bytes.start / 8, len]⟩
      out := out.push ⟨"data", b.closed, b.id, ← words prior none start len⟩
    start := start + len
  return out

private def rightCode : Right → Nat
  | .read => 0
  | .write => 1
  | .accumulate _ => 2

private def kernelData (events : Trace) (kind : String) (i id : Nat)
    (parts : List (Memory.Shard S)) (xs : Array UInt64) (rank : Nat) (all : Bool)
    (stored : Option Slice := none) : Except String Trace := do
  let mut out := events
  let mut start := 0
  for part in parts do
    let length := part.bytes.length / 8
    if all || part.device == rank then
      for (j, count) in chunks 0 length do
        let (header, offset) := match stored with
          | none => (#[part.device, start+j, count], start+j)
          | some v => (#[v.region, part.bytes.start / 8 + j, count], v.first+start+j)
        out := out.push ⟨kind, i, id, header⟩
        out := out.push ⟨"data", i, id, ← words xs none offset count⟩
    start := start + length
  return out

private def dispatch (d : Protocol.Direct S n) (inputs : Reference.WindowInputs)
    (r : Fin n) (i first : Nat) (k : SliceKernel) (events : Trace) : Except String Trace := do
  let mut out := events
  let mut outputs := #[]
  let some main := k.params.findIdx? (·.mode != .read) | throw "missing kernel output"
  let some (dst, _) := inputs.kernel[first+main]? | throw "missing kernel snapshot"
  let primary := Storage.parts d.placement.toHom dst.view
  for j in [:k.params.size] do
    let id := first+j
    let some (w, xs) := inputs.kernel[id]? | throw "missing kernel snapshot"
    let parts := Storage.parts d.placement.toHom w.view
    if w.right == .read && k.relative j then
      let mut pos := 0
      for dest in primary do
        let stop := pos + dest.bytes.length / 8
        let mut offset := 0
        for src in parts do
          let last := offset + src.bytes.length / 8
          let lo := max offset (pos - (k.halo j false).toNat)
          let hi := min last (stop + (k.halo j true).toNat)
          if lo < hi && (src.device == r.val || dest.device == r.val) then
            for (start, count) in chunks 0 (hi-lo) do
              out := out.push ⟨"slice-input", i, id, #[src.device, dest.device, lo+start, count]⟩
              out := out.push ⟨"data", i, id, ← words xs none (lo+start) count⟩
          offset := last
        pos := stop
    else if w.right == .read then out ← kernelData out "slice-input" i id parts xs r.val true
    else outputs := outputs.push (id, parts, xs)
  let some (_, primary, _) := outputs[0]? | throw "missing primary output"
  let owners := fun ps : List (Memory.Shard S) => ps.map fun p => (p.device, p.bytes.length)
  for (id, parts, xs) in outputs do
    out ← kernelData out "slice-output" i id primary xs r.val (owners primary != owners parts)
  return out

private def project (ix : Index d) (program : Array Op) (inputs : Reference.WindowInputs)
    (domains : Array Nat) (r : Fin n) : Except String Trace := do
  let mut events := #[]
  let mut partials : Partials := {}
  let decls := declarations program
  for op in program, i in [:program.size] do
    let .memory action := op | continue
    let moves := ix.moves[i]?.getD #[]
    let controls := (ix.controls[i]?.getD #[]).map (·.project r)
    let mut fences := #[]
    let mut result : Option Event := none
    match action with
    | .lend id w =>
      events := events.push ⟨"slice-open", i, id, #[w.view.region, rightCode w.right,
        w.right.group?.getD 0, w.view.ty.code, w.view.count]⟩
    | .dispatch id k _ => events ← dispatch d inputs r i id k events
    | .reclaim id last =>
      events := events.push ⟨"slice-wait", i, id, #[last.toNat]⟩
      if last then
        let some (.lend _ w) := decls[id]?.join | throw "missing slice argument"
        if w.right != .read then
          let some final := inputs.before[i]? | throw "missing kernel result at wait"
          for (key, arg) in kernelGroup decls id w do
            events ← kernelData events "slice-stored" i key (Storage.parts d.placement.toHom arg.view)
              final r.val false (some arg.view)
    | .shardSum v field | .shardFill v field =>
      let kind := match action with | .shardSum .. => "shard-read" | _ => "shard-write"
      let some values := inputs.before[i]? | throw "missing reference state for shard access"
      let mut start := v.first
      for part in Storage.parts d.placement.toHom v do
        let count := part.bytes.length / 8
        if part.device == r.val then
          events := events.push ⟨kind, i, v.region, #[field, d.index part.owner, part.bytes.start / 8, count]⟩
          events := events.push ⟨"data", i, v.region, ← words values none start count⟩
        start := start + count
    | .borrow id w =>
      let b ← ix.batch id
      let some first := b.plan.ranks.head? | throw "empty window"
      events := events.push ⟨"open", i, id, #[w.view.region, b.plan.borrower, first.val,
        rightCode w.right, w.right.group?.getD 0, b.plan.ranks.length, b.plan.rows.length]⟩
    | .sum id _ | .maximum id _ | .put id _ =>
      let b ← ix.batch id
      let write := match action with | .put _ v => some v | _ => none
      let prior := inputs.before.getD i #[]
      if let some dest := action.readDest? then
        let isMax := action matches .maximum ..
        events := events.push ⟨if isMax then "read-max" else "read", i, id, #[dest]⟩
        if b.plan.ranks.head? == some r then
          let v := b.window.view
          let sum := Reference.windowSum v prior isMax
          result := some ⟨"result", i, id, #[sum.toNat]⟩
      else
        events := events.push ⟨"write", i, id, #[(write.getD 0).toNat]⟩
      for x in moves do
        if x.route == .mpiWindow then
          fences := fences.push (Obligation.mk ⟨i, id, .fenced x.owner.val x.offset x.count⟩ 0)
        events ← ordinary ix r domains x prior write events
    | .add id _ arg =>
      let field := match arg with | .field _ => true | _ => false
      let (next, out) ← issue (← ix.batch id) inputs i r field partials events
      partials := next
      events := out
    | .close id last =>
      events := events.push ⟨"close", i, id, #[if last then 1 else 0]⟩
      let b ← ix.batch id
      if b.window.right == .write then
        let some prior := inputs.before[i]? | throw "missing reference state at write close"
        events ← stored b r prior events
      if last && !moves.isEmpty then
        let some prior := inputs.before[i]? | throw "missing reference state at commit"
        events ← commit ix r moves inputs partials prior events
    | _ => continue
    let mut spans := #[]
    for o in controls do
      match o.call.phase with
      | .fenced .. => spans := spans.push o
      | _ => events ← control ix r domains o events
    unless spans == fences do throw s!"fence schedule disagrees with transfers at {i}"
    if let some e := result then events := events.push e
  return events

/-- Build the expected rank streams from the certified schedule. Only this
    offline path expands the trace or interprets full logical regions. -/
def expected (s : Schedule d ops) (inputs : Reference.WindowInputs) (domains : Array Nat) :
    Except String (Fin n → Except String Trace) := do
  let ix ← index s
  return project ix ops inputs domains

/-- Evidence over decoded records. File parsing and the observation hooks
    remain outside Lean's trust boundary for the physical execution. -/
structure Matches (s : Schedule d ops) (inputs : Reference.WindowInputs) (domains : Array Nat)
    (actual : Fin n → Trace) : Prop where
  streams : ∃ predicted, expected s inputs domains = .ok predicted ∧
    ∀ r, predicted r = .ok (actual r)

def compareRun (s : Schedule d ops) (inputs : Reference.WindowInputs) (domains : Array Nat)
    (actual : Fin n → Trace) : Except String (PLift (Matches s inputs domains actual)) := do
  match h : expected s inputs domains with
  | .error e => throw e
  | .ok predicted =>
    let same ← RankTrace.compareRanks predicted actual
    return ⟨⟨predicted, h, same.down⟩⟩

theorem Matches.unique {s : Schedule d ops} {inputs : Reference.WindowInputs} {domains : Array Nat}
    {a b : Fin n → Trace} (ha : Matches s inputs domains a) (hb : Matches s inputs domains b) :
    a = b := by
  obtain ⟨p, hp, hpa⟩ := ha.streams
  obtain ⟨q, hq, hqb⟩ := hb.streams
  have eq := Except.ok.inj (hp.symm.trans hq)
  subst q
  exact funext fun r => Except.ok.inj ((hpa r).symm.trans (hqb r))

end LLVOS.Window.Native
