module

public import LLVOS.Control.Check

@[expose] public section

/-! Project explicit choice protocols onto rank-local, finite control
    regions. Between two uniform program points, a rank may compute,
    print, decide or receive. All collective effects, including implicit
    storage barriers, remain in uniform control. A local region may itself
    be enclosed in an unbounded loop with a uniform back edge. -/

namespace LLVOS.Control.Protocol

structure Region where
  root : Nat
  join : Nat
  inside : List Nat
  choices : List Nat := []
  deriving Inhabited, Repr, Lean.ToJson

def decision? : Action → Option Nat
  | .decide id _ | .receive id => some id
  | _ => none

/-- The boolean distinguishes the unique deciding role from receipt. -/
abbrev Turn := Nat × Bool

def turns (b : Block) : List Turn :=
  b.actions.toList.filterMap fun a => (decision? a).map (·, a matches .decide ..)

def consume (pending : List Turn) : List Turn → Option (List Turn)
  | [] => some pending
  | t :: ts => match pending with
    | [] => none
    | h :: tail => if t = h then consume tail ts else none

theorem consume_iff {pending taken rest : List Turn} :
    consume pending taken = some rest ↔ pending = taken ++ rest := by
  induction taken generalizing pending with
  | nil => simp [consume]
  | cons t ts ih =>
    cases pending with
    | nil => simp [consume]
    | cons h tail =>
      by_cases eq : t = h
      · simp [consume, eq, ih]
      · simp [consume, eq, Ne.symm eq]

theorem sequential {pending a b next rest : List Turn}
    (first : consume pending a = some next) (second : consume next b = some rest) :
    consume pending (a ++ b) = some rest := by
  rw [consume_iff, consume_iff.mp first, consume_iff.mp second, List.append_assoc]

def bit (s : Nat) (v : SSA.Value) : Bool :=
  match v with
  | .lit .. => false
  | .reg j => s.testBit j

/-- Find the first point reached by *every* path from this split. The
    virtual exit permits different return blocks. Reject local cycles
    which could withhold a notification or a collective indefinitely. -/
def untilJoin (g : SSA.Graph) (root join : Nat) : Option (List Nat) := Id.run do
  let mut seen := (Array.replicate (g.size + 1) false).set! join true
  let mut q := #[root]
  let mut done := #[]
  let mut indegree := Array.replicate g.size 0
  seen := seen.set! root true
  for i in [:g.size] do
    let some j := q[i]? | break
    let ds := g[j]!.exit.targets
    if ds.isEmpty && join != g.size then return none
    for k in ds do
      if k == join then continue
      if k == root then return none
      indegree := indegree.modify k (· + 1)
      if !seen[k]! then
        seen := seen.set! k true
        q := q.push k
  done := done.push root
  for i in [:q.size] do
    let some j := done[i]? | return none
    for k in g[j]!.exit.targets do
      if k == join then continue
      indegree := indegree.modify k (· - 1)
      if indegree[k]! == 0 then done := done.push k
  return some (done.toList.drop 1)

def region (g : SSA.Graph) (root : Nat) : Except String Region := do
  let mut i := root
  for _ in [:g.size+1] do
    i := g[i]!.exit.targets.headD g.size
    if i == root then break
    if let some body := untilJoin g root i then return ⟨root, i, body, []⟩
    if i == g.size then break
  throw s!"rank-dependent cycle at block {root}: receive and rejoin before the next iteration"

abbrev Results := Array (Option (Nat × Nat))

def decisionResults (c : Code) : Results := Id.run do
  let mut results := Array.replicate (SSA.registers c.scalar 3) none
  for b in c.blocks, i in [:c.blocks.size] do
    let mut k := 0
    for a in b.actions do
      unless a.scalar do continue
      if let some d := decision? a then
        let (dst, _) := c.scalar[i]!.body[k]!
        results := results.set! dst (some (d, i))
      k := k + 1
  return results

def agreed (results : Results) (p : SSA.Phi) : Option Nat := do
  let (_, .reg first) ← p.inputs[0]? | none
  let (d, _) ← results[first]?.join
  for (_, x) in p.inputs do
    let .reg j := x | none
    let (other, _) ← results[j]?.join
    guard (d == other)
  return d

/-- Propagate rank dependence through ordinary SSA, including the
    implicit data dependency of a phi on its incoming edge. A phi of
    confirmed decisions needs a separate, checked coverage certificate. -/
def rankDependence (c : Code) (results : Results) : Except String (Nat × List Region) := do
  let mut marked := 1 -- register zero is %rank
  let mut regions : List Region := []
  let mut localPhi := 0
  for b in c.blocks, i in [:c.blocks.size] do
    let mut k := 0
    for a in b.actions do
      unless a.scalar do continue
      let (dst, _) := c.scalar[i]!.body[k]!
      if (decision? a).isSome || (a matches .read _ (some _)) || (a matches .scratch (.load ..)) then
        marked := marked ||| (1 <<< dst)
      k := k + 1
  for _ in [:SSA.registers c.scalar 3 + c.blocks.size + 1] do
    let before := marked
    let prior := localPhi
    for b in c.scalar, i in [:c.scalar.size] do
      for p in b.phis do
        if (agreed results p).isNone &&
            (localPhi.testBit i || p.inputs.any (fun x => bit marked x.2)) then
          marked := marked ||| (1 <<< p.dst)
      for (dst, e) in b.body do
        if e.uses.any (fun x => bit marked x.2) then marked := marked ||| (1 <<< dst)
      if b.exit.uses.any (fun x => bit marked x.2) && !regions.any (·.root == i) then
        let r ← region c.scalar i
        for j in r.join :: r.inside do localPhi := localPhi ||| (1 <<< j)
        regions := r :: regions
    if marked == before && prior == localPhi then return (marked, regions)
  throw "nonconvergent rank dependence"

def splits (c : Code) (results : Results) : Except String (List Region) := do
  let (marked, regions) ← rankDependence c results
  for b in c.blocks, i in [:c.blocks.size] do
    for a in b.actions do
      if let .readRange _ _ arg .. := a then
        if bit marked arg then
          throw s!"rank-dependent window offset in block {i} requires a uniform i64 register"
      if let .invoke _ _ args := a then
        if args.any (bit marked ·) then
          throw s!"rank-dependent worker input in block {i} requires a field or an agreed value"
      if let .apply _ arg := a then
        if bit marked arg then
          throw s!"rank-dependent worker input in block {i} requires a field or an agreed value"
  let outer := regions.filter fun r => !regions.any fun t => t.inside.contains r.root
  for r in regions do
    unless outer.any (fun p => p.root == r.root || p.inside.contains r.root) do
      throw s!"cyclic rank-dependent control at block {r.root}"
  return outer

def regions (c : Code) : Except String (List Region) := do
  let results := decisionResults c
  let mut out := []
  let mut used : List Nat := []
  let mut interior : List Nat := []
  let preds := SSA.predecessors c.scalar
  for r in ← splits c results do
    let mut choices := []
    let mut progress := Array.replicate c.blocks.size 0
    for j in r.inside do
      if interior.contains j then throw "overlapping rank regions must have a common join"
      unless preds[j]!.all (fun i => i == r.root || r.inside.contains i) do
        throw s!"entry to rank region at block {j} bypasses issuing split {r.root}"
      interior := j :: interior
      -- untilJoin returns a topological ordering. A rank may skip choices
      -- which do not concern it. It can never go backwards or pay twice.
      let mut next := progress[j]!
      for a in c.blocks[j]!.actions do
        if a.op?.isSome then
          throw s!"rank-dependent collective or resource operation in block {j} before uniform join"
        if let some d := decision? a then
          if d < next then throw s!"duplicate or out-of-order choice {d} in block {j}"
          next := d+1
          unless choices.contains d do choices := d :: choices
      for e in c.blocks[j]!.edges do
        if e.dest != r.join then progress := progress.modify e.dest (max next)
    for j in r.root :: r.inside do
      for e in c.blocks[j]!.edges do
        unless e.moves.isEmpty && e.drops.isEmpty do
          throw s!"rank-dependent change of linear resources on edge {j} -> {e.dest}"
    for id in choices do
      if used.contains id then throw s!"choice {id} reuses a consumed right in another region"
      used := id :: used
    out := { r with choices := choices.mergeSort } :: out
  for b in c.blocks, i in [:c.blocks.size] do
    if !interior.contains i then
      for a in b.actions do
        if (decision? a).isSome then throw s!"choice in block {i} requires an explicit rank split"
    for p in c.scalar[i]!.phis do
      if let some d := agreed results p then
        unless out.any (fun r => r.join == i && r.choices.contains d && p.inputs.all fun inp =>
            match inp.2 with
            | .reg x => results[x]!.any (fun loc => r.inside.contains loc.2)
            | _ => false) do
          throw s!"decision phi in block {i} does not join the issuing rank region"
  let actions := c.blocks.flatMap (·.actions)
  for d in [:c.choices.size] do
    let owners := actions.filter fun a => (a matches .decide ..) && decision? a == some d
    let receivers := actions.filter fun a => a == .receive d
    unless used.contains d && owners.size == 1 && !receivers.isEmpty do
      throw s!"choice {d} needs one decision and explicit receipt"
  return out.reverse

/-- Evaluate only constants derived from the rank and launch dimensions.
    Unknown conditions are explored on both sides by the projection check. -/
def known (valid : Nat) (x : SSA.Value) : Bool :=
  match x with
  | .lit .. => true
  | .reg id => valid.testBit id

/-- During structural checking an unbound parameter, and hence every
    condition depending on it, must stay unknown despite its placeholder. -/
def constants (g : SSA.Graph) (rank size nodes : Nat) (rankOnly := false)
    (unbound : Nat := 0) :
    Nat × Array UInt64 := Id.run do
  let mut valid := if rankOnly then 1 else 7
  let mut values := #[rank.toUInt64, size.toUInt64, nodes.toUInt64] ++
    Array.replicate (SSA.registers g 0) 0
  for _ in [:g.size+1] do
    let before := valid
    for b in g do
      for (id, e) in b.body do
        if e matches .external .. | .fpExternal .. then continue
        if 3 ≤ id && id < 3 + unbound then continue
        if !valid.testBit id && e.uses.all (fun x => known valid x.2) then
          values := values.set! id (e.eval values)
          valid := valid ||| (1 <<< id)
    if before == valid then break
  return (valid, values)

def selected (facts : Nat × Array UInt64) (e : SSA.Exit) : List Nat :=
  if e.uses.all (fun u => known facts.1 u.2) then (e.next facts.2).toList
  else e.targets.eraseDups

def projection (c : Code) (r : Region) (rank : Nat) : List Turn :=
  (r.choices.filter (fun i => c.choices[i]!.participates rank)).map
    (fun i => (i, c.choices[i]!.owner == rank))

/-- At source-check time only rank identities in declarations are known.
    A role must have at least one feasible procedure. At binding time
    every procedure still feasible at the actual launch must be correct. -/
def possible (c : Code) (r : Region) (rank : Nat) (unbound : Nat := 0) : Bool := Id.run do
  let facts := constants c.scalar rank 0 0 true unbound
  let mut states := (Array.replicate (c.blocks.size+1) ([] : List (List Turn))).set!
    r.root [projection c r rank]
  for j in r.root :: r.inside do
    let performed := if j == r.root then [] else turns c.blocks[j]!
    let ds := selected facts c.scalar[j]!.exit
    for pending in states[j]! do
      let some rest := consume pending performed | continue
      for k in (if ds.isEmpty then [c.blocks.size] else ds) do
        unless states[k]!.contains rest do states := states.modify k (rest :: ·)
  return states[r.join]!.contains []

def validate (c : Code) (unbound : Nat := 0) : Except String Unit := do
  for r in ← regions c do
    let named := r.choices.flatMap fun id =>
      let d := c.choices[id]!
      d.owner :: (d.receivers.map Array.toList).getD []
    for rank in named.eraseDups do
      unless possible c r rank unbound do
        throw s!"rank {rank} has no path matching its execution or receive rights from block {r.root}"

abbrev Facts := Nat × Array UInt64
abbrev Ledger := Array (Option (List Turn))

def successors (c : Code) (facts : Facts) (i : Nat) :=
  let ds := selected facts c.scalar[i]!.exit
  if ds.isEmpty then [c.blocks.size] else ds

def payment (c : Code) (r : Region) (i : Nat) :=
  if i == r.root then [] else turns c.blocks[i]!

/-- Finite paths in the rank projection. Unknown conditions permit all
    successors, including ones never taken in a particular test run. -/
inductive Route (c : Code) (r : Region) (facts : Facts) : Nat → Nat → List Turn → Prop
  | stop (i) : Route c r facts i i []
  | step {i j k ts} (src : i ∈ r.root :: r.inside)
      (edge : j ∈ successors c facts i) (tail : Route c r facts j k ts) :
      Route c r facts i k (payment c r i ++ ts)

def consistent (c : Code) (r : Region) (facts : Facts) (table : Ledger) (i : Nat) : Bool :=
  match table[i]?.join with
  | none => true
  | some rights => (successors c facts i).all fun j =>
    match table[j]?.join with
    | none => false
    | some rest => rights == payment c r i ++ rest

theorem Route.account {c r facts i j ts} (path : Route c r facts i j ts) {table : Ledger}
    (ok : (r.root :: r.inside).all (consistent c r facts table))
    {rights} (start : table[i]?.join = some rights) :
    ∃ remaining, table[j]?.join = some remaining ∧ rights = ts ++ remaining := by
  induction path generalizing rights with
  | stop => exact ⟨_, start, rfl⟩
  | step src edge _ ih =>
    have h := List.all_eq_true.mp ok _ src
    simp only [consistent, start] at h
    have one := List.all_eq_true.mp h _ edge
    split at one <;> try contradiction
    next rest future =>
      obtain ⟨remaining, last, eq⟩ := ih future
      exact ⟨_, last, by rw [beq_iff_eq.mp one, eq, List.append_assoc]⟩

def Conforms (c : Code) (r : Region) (rank : Nat) (facts : Facts) : Prop :=
  ∀ ts, Route c r facts r.root r.join ts →
    ts = projection c r rank ∧ (ts.map Prod.fst).Nodup

theorem projected {c r rank facts} {table : Ledger}
    (start : table[r.root]?.join = some (projection c r rank))
    (last : table[r.join]?.join = some [])
    (distinct : ((projection c r rank).map Prod.fst).Nodup)
    (ok : (r.root :: r.inside).all (consistent c r facts table)) : Conforms c r rank facts := by
  intro ts path
  obtain ⟨rest, h, eq⟩ := path.account ok start
  have done := Option.some.inj (h.symm.trans last)
  rw [done, List.append_nil] at eq
  exact ⟨eq.symm, eq ▸ distinct⟩

def located (src : SourceMap) (n : Nat) (site : Option SourceSite) (msg : String) : String :=
  match site with
  | some s =>
    let file := if src.file.isEmpty then "" else src.file ++ ": "
    s!"{file}line {s.line}: {msg} ({s.name})"
  | none =>
    msg ++ s!". To find the source line, run 'llvos --run-ref FILE.llo {n}' on the original .llo source with the same LLVOS_PLACEMENT."

def checkReads (c : Code) (src : SourceMap) (i : Nat) {n : Nat}
    (owner : Nat → Fin n) (rank : Option Nat) : Except String Unit := do
  let mut k := 0
  for a in c.blocks[i]!.actions do
    let .read _ (some pid) := a | continue
    let allowed := pid < c.layout.size n && match rank with
      | some r => (owner pid).val == r
      | none => n == 1
    unless allowed do
      let msg := match rank with
        | some r => s!"rank {r} cannot read PID {pid} in block {i}"
        | none => s!"PID {pid} requires a rank-local extraction"
      let site := do
        let b ← src.blocks[i]?
        let reads ← src.extracts[i]?
        let s ← reads[k]?
        pure { s with name := s!"{b.name}, {s.name}" }
      throw <| located src n site msg
    k := k + 1

/-- A rank holds exactly the suffix of its projected protocol. At a
    reconvergence the suffix must be the same regardless of the path. -/
def checkRank (c : Code) (r : Region) (n rank : Nat) (owner : Nat → Fin n)
    (facts : Facts) (src : SourceMap := {}) : Except String (PLift (Conforms c r rank facts)) := do
  let expected := projection c r rank
  -- The virtual exit has no terminator. Locate it at the split instead.
  let atBlock := fun i => located src n src.blocks[if i == c.blocks.size then r.root else i]?
  let mut states := (Array.replicate (c.blocks.size+1) (none : Option (List Turn))).set! r.root (some expected)
  for j in r.root :: r.inside do
    let some pending := states[j]! | continue
    let mut rest := pending
    if j != r.root then
      checkReads c src j owner (some rank)
      let performed := turns c.blocks[j]!
      let some future := consume pending performed |
        throw <| atBlock j s!"rank {rank}, block {j}: wrong execution or receive right, expected {repr pending}, got {repr performed}"
      rest := future
    for target in successors c facts j do
      if let some prev := states[target]! then
        unless prev == rest do
          throw <| atBlock target s!"rank {rank} has inconsistent receive rights on entry to block {target}"
      states := states.set! target (some rest)
  if last : states[r.join]?.join = some [] then
    if start : states[r.root]?.join = some expected then
      if distinct : (expected.map Prod.fst).Nodup then
        if ok : (r.root :: r.inside).all (consistent c r facts states) then
          return ⟨projected start last distinct ok⟩
    throw <| atBlock r.root s!"rank {rank} has an invalid projection at block {r.root}"
  else throw <| atBlock r.join s!"rank {rank} has an unconsumed choice at join {r.join}"

def allChecked {α : Type} (P : α → Prop) (check : ∀ a, Except String (PLift (P a))) :
    (xs : List α) → Except String (PLift (∀ a ∈ xs, P a))
  | [] => .ok ⟨by simp⟩
  | x :: xs => do
    let h ← check x
    let hs ← allChecked P check xs
    return ⟨by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.down
      · exact hs.down a ha⟩

def rankFacts (c : Code) (n : Nat) (rank : Fin n) :=
  constants c.scalar rank.val n (c.layout.size n)

structure Bound (c : Code) (n : Nat) where
  regions : List Region
  conforms : ∀ rank : Fin n, ∀ r ∈ regions, Conforms c r rank.val (rankFacts c n rank)

def bind (p : Checked) (n : Nat) : Except String (Bound p.code n) := do
  let owner ← p.program.checkLaunch n
  let c := p.code
  let rs ← regions c
  for choice in c.choices, id in [:c.choices.size] do
    unless choice.owner < n && (choice.targets n).all (· < n) do
      throw <| located p.source n p.source.choices[id]? s!"choice {id} names a rank outside MPI world of size {n}"
  for i in [:c.blocks.size] do
    if rs.any (·.inside.contains i) then continue
    checkReads c p.source i owner none
  if h : rs = [] then return ⟨rs, by simp [h]⟩
  let valid := fun rank : Fin n => fun r => Conforms c r rank.val (rankFacts c n rank)
  let checked ← allChecked (fun rank => ∀ r ∈ rs, valid rank r)
    (fun rank =>
      let facts := rankFacts c n rank
      allChecked (valid rank) (fun r => checkRank c r n rank.val owner facts p.source) rs)
    (List.finRange n)
  return ⟨rs, fun r => checked.down r (List.mem_finRange r)⟩

end LLVOS.Control.Protocol

namespace LLVOS.Control

def Checked.decode (s : String) : Except String Checked := do
  let p ← Checked.decodeGraph s
  Protocol.validate p.code
  return p

end LLVOS.Control
