module

public import LLVOS.Control.Protocol
public import LLVOS.Storage

public section

/-! Admission with rank-private memory. Between consecutive host release
    barriers the ranks may make progress independently. For one uniform
    path, sum the individual peak byte counts in each host. Retain the
    alternatives at a uniform branch, so their peaks are never added just
    because they meet at the same successor. -/

namespace LLVOS.Control.Budget

private abbrev Bytes := Array Nat
private abbrev Table := Std.HashMap Nat Bytes

private structure Block where
  /-- One vector of per-rank peaks for each interval separated by a
      distributed free. A rank-private free has no synchronization. -/
  intervals : Array Bytes
  targets : List Nat
  deriving Inhabited

private def together (a b : Bytes) : Bytes := a.zipWith max b

private def summarize (p : Checked) (allocations : Table) (cols i : Nat) :
    Except String Block := do
  let entry := p.analysis.entries[i]!
  let mut owned := Array.replicate cols 0
  for (id, slot) in entry.slots do
    if slot matches .region .. then
      let some v := allocations[id]? | throw "missing carried storage"
      owned := owned.zipWith (· + ·) v
  let mut buffers := entry.privateBuffers
  let mut current := owned.map (· + Local.bytes buffers)
  let mut intervals := #[]
  let b := p.code.blocks[i]!
  for a in b.actions do
    match a with
    | .scratch op =>
      buffers ← Local.check buffers op
      unless op matches .alloc .. do continue
    | .resource (.memory (.alloc v)) =>
      let some sizes := allocations[v.region]? | throw "missing storage reservation"
      owned := owned.zipWith (· + ·) sizes
    | .resource (.memory (.free id)) =>
      let some sizes := allocations[id]? | throw "missing storage at release"
      intervals := intervals.push current
      owned := owned.zipWith (· - ·) sizes
      current := owned.map (· + Local.bytes buffers)
      continue
    | _ => continue
    current := together current (owned.map (· + Local.bytes buffers))
  return ⟨intervals.push current, b.edges.toList.map Edge.dest⟩

/-- Project the interior of each rank split in topological order. A rank
    may reach several alternatives, but it can only use one at a time.
    There are no distributed frees inside such a region. -/
private def collapse (p : Checked) (regions : List Protocol.Region) (n : Nat)
    (ranks : Array Nat) (blocks : Array Block) : Array Block := Id.run do
  let c := p.code
  let mut result := blocks
  let facts := ranks.map fun r => Protocol.constants c.scalar r n (c.layout.size n)
  for region in regions do
    let root := blocks[region.root]!
    let mut peaks := root.intervals.back!
    for f in facts, col in [:ranks.size] do
      let mut seen := (Array.replicate c.blocks.size false).set! region.root true
      for j in region.root :: region.inside do
        if !seen[j]! then continue
        peaks := peaks.modify col (max (blocks[j]!.intervals.back![col]!))
        for k in Protocol.selected f c.scalar[j]!.exit do seen := seen.set! k true
    let targets := if region.join < c.blocks.size then [region.join] else []
    result := result.set! region.root ⟨root.intervals.pop.push peaks, targets⟩
  return result

private def dominates (a b : Bytes) : Bool := (a.zipWith (fun x y => decide (y ≤ x)) b).all id

private structure History where
  peaks : List Bytes := []
  merged : Bool := false
  deriving Inhabited

/-- Keep incomparable paths apart. On exceptionally wide graphs, widen
    the frontier to a single conservative bound. Each component comes
    from a finite set of block peaks, even with an unbounded back edge. -/
private def update (h : History) (v : Bytes) : Option (History × Bytes) := Id.run do
  if h.peaks.any (dominates · v) then return none
  let keep := h.peaks.filter (!dominates v ·)
  if h.merged || keep.length ≥ 64 then
    let bound := keep.foldl together v
    return some (⟨[bound], true⟩, bound)
  return some (⟨v :: keep, false⟩, v)

private def admit (v domains : Bytes) (limit : Nat) : Except String Unit := do
  let mut totals := Array.replicate (max 1 domains.size) 0
  for r in [:v.size] do
    let host := domains[r]?.getD 0
    totals := totals.modify host (· + v[r]!)
  for amount in totals, leader in [:totals.size] do
    if amount > limit then throw s!"host led by rank {leader} needs {amount} arena bytes, limit is {limit}"

/-- The zero-length domain map used for offline inspection represents
    one host. Without a host limit only this rank's peak is requested. -/
def check (p : Checked) (regions : List Protocol.Region) (n rank : Nat)
    (domains : Array Nat) (commands : List (Nat × Storage.Command)) : Except String Nat := do
  let limit := p.program.policy.hostLimit
  let ranks := if limit.isSome then Array.range n else #[rank]
  let col := if limit.isSome then rank else 0
  let mut sizes : Table := {}
  for (id, cmd) in commands do sizes := sizes.insert id (ranks.map cmd.reserve)
  let summaries ← (Array.range p.code.blocks.size).mapM (summarize p sizes ranks.size)
  let blocks := collapse p regions n ranks summaries
  let mut seen := Array.replicate blocks.size ({} : History)
  let mut work := #[(0, Array.replicate ranks.size 0)]
  let mut i := 0
  let mut peak := 0
  while i < work.size do
    let (pc, previous) := work[i]!
    i := i+1
    let some (history, incoming) := update seen[pc]! previous | continue
    seen := seen.set! pc history
    let b := blocks[pc]!
    let mut current := incoming
    for interval in b.intervals, j in [:b.intervals.size] do
      current := if j == 0 then together current interval else interval
      peak := max peak current[col]!
      if let some cap := limit then admit current domains cap
    for dst in b.targets do work := work.push (dst, current)
  return peak

end LLVOS.Control.Budget
