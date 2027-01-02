module

public import LLVOS.LLO1.Parse

@[expose] public section

namespace LLVOS.LLO1.Linear
open SSA (Ty Value)
open ABI (Access)

/-- A boundary is the sum of relative cuts starting at the root. The
    original upper bound has its own representation, even for empty inputs.
    Equality of dynamic boundaries requires the same dominating SSA values. -/
abbrev Boundary := List Value

structure Piece where
  root : Nat
  ty : Ty
  privateLength : Option Value
  writable : Bool
  lo : Boundary := []
  hi : Option Boundary := none
  deriving Inhabited, DecidableEq

def Piece.whole (p : Piece) : Bool := p.lo.isEmpty && p.hi.isNone

def Piece.length? (p : Piece) : Option Nat := do
  let offset := fun (b : Boundary) => b.foldlM (init := 0) fun n v => do
    let .lit x := v | none
    return n + x.toNat
  let last ← match p.hi with
    | some b => offset b
    | none => do
      let some (.lit n) := p.privateLength | none
      pure n.toNat
  return last - (← offset p.lo)

structure Loan where
  owner : Nat
  access : Access
  deriving DecidableEq, Inhabited

def compatible (a b : Access) : Bool :=
  a == b && (a == .read || a.reducing)

/-- Each live handle owns a disjoint piece. Each ticket records individual
    loans, including repeated contributions to the same slice. Completed
    contributions are runtime data and never affect the join invariant. -/
structure State where
  owners : List (Nat × Piece) := []
  pending : List (Nat × List Loan) := []
  deriving Inhabited

def initial (sig : Signature) : State := Id.run do
  let mut owners := []
  for p in sig.params, i in [:sig.params.size] do
    if p.access != .scalar then
      let piece : Piece := {root := i, ty := p.ty, privateLength := none, writable := p.access == .mut}
      owners := (i, piece) :: owners
  return {owners}

def State.loans (s : State) : List Loan := s.pending.flatMap Prod.snd

def State.owner (s : State) (id : Nat) : Except Diagnostic Piece := do
  let some p := s.owners.lookup id |
    throw <| diagnostic .invalidReference "not a live allocation or slice"
  return p

def borrowed (a : Access) : Diagnostic :=
  diagnostic .loanConflict <| match a with
  | .mut => "outstanding mutable borrow"
  | .read => "outstanding shared borrow"
  | _ => "outstanding reduction borrow"

def State.free (s : State) (id : Nat) : Except Diagnostic Piece := do
  let p ← s.owner id
  if let some loan := s.loans.find? (·.owner == id) then throw (borrowed loan.access)
  return p

def State.drop (s : State) (id : Nat) : State :=
  {s with owners := s.owners.filter (·.1 != id)}

def State.put (s : State) (id : Nat) (piece : Piece) : State :=
  {s with owners := (id, piece) :: s.owners}

def State.wait (s : State) (t : Nat) : State :=
  {s with pending := s.pending.filter (·.1 != t)}

def step (s : State) (a : Action) : Except Diagnostic State := do
  match a with
  | .calc .. | .intrinsic .. => return s
  | .alloc dst ty n _ =>
    return s.put dst {root := dst, ty, privateLength := some n, writable := true}
  | .load _ ty x i =>
    let p ← s.owner x
    unless p.ty == ty do throw <| diagnostic .typeMismatch s!"load expects {p.ty}, got {ty}"
    for l in s.loans do
      if l.owner == x && l.access != .read then throw (borrowed l.access)
    if let .lit j := i then
      if let some n := p.length? then
        if j.toNat >= n then throw <| diagnostic .invalidRange "entry load out of bounds"
    return s
  | .split left right x k =>
    let p ← s.free x
    if let .lit n := k then
      if n == 0 || n.toNat >= 2^63 || (p.length?.any (n.toNat >= ·)) then
        throw <| diagnostic .invalidRange "split must be strictly inside the slice"
    let cut := k :: p.lo
    return ((s.drop x).put left {p with hi := some cut}).put right {p with lo := cut}
  | .merge dst left right =>
    let l ← s.free left
    let r ← s.free right
    unless left != right && l.root == r.root && l.hi == some r.lo do
      throw <| diagnostic .invalidRange "merge requires adjacent slices of one region in ascending order"
    return ((s.drop left).drop right).put dst {l with hi := r.hi}
  | .launch dst _ args =>
    let mut loans : List Loan := []
    let mut length : Option Nat := none
    for arg in args do
      let .slice x ty access := arg | continue
      let p ← s.owner x
      unless p.ty == ty do throw <| diagnostic .typeMismatch s!"launch expects {ty}, got {p.ty}"
      if access.output then
        unless p.writable do throw <| diagnostic .loanConflict "read-only slice passed to a writable parameter"
        if let some n := p.length? then
          if length.any (· != n) then throw <| diagnostic .invalidRange "launch output length mismatch"
          length := some n
      for l in loans ++ s.loans do
        if l.owner == x && !compatible l.access access then throw (borrowed l.access)
      loans := ⟨x, access⟩ :: loans
    return {s with pending := (dst, loans) :: s.pending}
  | .wait t =>
    unless (s.pending.lookup t).isSome do
      if (s.owners.lookup t).isSome then throw <| diagnostic .unknownTicket "unknown ticket"
      throw <| diagnostic .alreadyWaited "ticket already waited, moved or not available on this path"
    return s.wait t
  | .release x =>
    let p ← s.free x
    unless p.whole && p.privateLength.isSome do
      throw <| diagnostic .resourceState "release requires a whole private allocation"
    return s.drop x

def finish (s : State) : Except Diagnostic Unit := do
  unless s.pending.isEmpty do throw <| diagnostic .unjoinedOperation "unconsumed launch ticket"
  if s.owners.any (·.2.privateLength.isSome) then
    throw <| diagnostic .unreleasedAllocation "allocation not released"
  -- Only split and merge can change the partition of an external caller's
  -- array. Neither operation can remove any part of it or grant new rights.

/-- Read every source in the old state. Rename loans and owners together so
    one edge can swap two regions or carry a live ticket and its slice. -/
def move (s : State) (moves : Array Move) (pred : Nat) : Except Diagnostic State := do
  let mut renames := []
  for m in moves do
    let some src := m.inputs.lookup pred | throw <| diagnostic .invalidReference "missing linear phi input"
    if (renames.lookup src).isSome then throw <| diagnostic .consumedName "duplicate linear phi move"
    if m.ticket then
      unless (s.pending.lookup src).isSome do throw <| diagnostic .unknownTicket "phi requires a live ticket"
    else discard <| s.owner src
    renames := (src, m.dst) :: renames
  let rename := fun id => (renames.lookup id).getD id
  let owners := s.owners.map fun (id, p) => (rename id, p)
  let pending := s.pending.map fun (id, loans) =>
    (rename id, loans.map fun l => {l with owner := rename l.owner})
  unless ((owners.map Prod.fst) ++ (pending.map Prod.fst)).Nodup do
    throw <| diagnostic .resourceState "linear phi would overwrite a live handle"
  return {owners, pending}

def sameLoans (a b : List Loan) : Bool :=
  let key := fun l : Loan => l.owner * Access.all.size + l.access.code
  (a.map key).mergeSort == (b.map key).mergeSort

def agree (s t : State) (moves : Array Move) : Bool := Id.run do
  if s.pending.length != t.pending.length || s.owners.length != t.owners.length then return false
  for (id, loans) in s.pending do
    let some other := t.pending.lookup id | return false
    if !sameLoans loans other then return false
  if (s.owners.map (·.2.root)).mergeSort != (t.owners.map (·.2.root)).mergeSort then return false
  for (id, p) in s.owners do
    let some q := t.owners.lookup id | return false
    if p == q then continue
    unless p.whole && q.whole && p.privateLength.isSome && p.privateLength == q.privateLength &&
        p.ty == q.ty && moves.any (fun m => !m.ticket && m.dst == id) &&
        !s.loans.any (·.owner == id) && !t.loans.any (·.owner == id) do return false
  return true

def invariantCuts (s : State) (idx : SSA.Index) (defs : SSA.Defs) (dest : Nat) : Bool :=
  s.owners.all fun (_, p) =>
    (p.lo ++ p.hi.getD []).all fun v => match v with
      | .lit _ => true
      | .reg x => (defs[x]?.join).any fun d => d.block != dest && idx.dominates d.block dest

def validate (f : Function) (rows : Array Positions) (idx : SSA.Index) (defs : SSA.Defs) :
    Except Diagnostic Unit := do
  let mut inputs : Array (Option State) := (Array.replicate f.blocks.size none).set! 0 (some (initial f.toSignature))
  for i in idx.order do
    let b := f.blocks[i]!
    let some first := inputs[i]! | throw <| failAt rows[i]!.term "missing linear state"
    let mut s := first
    for a in b.body, line in rows[i]!.body do
      s ← (step s a).mapError (·.onLine line)
    if b.exit matches .ret then (finish s).mapError (·.onLine rows[i]!.term)
    for j in b.exit.targets do
      let moves := f.blocks[j]!.moves
      let state ← (move s moves i).mapError (·.onLine rows[i]!.term)
      if let some other := inputs[j]! then
        unless agree state other moves && invariantCuts state idx defs j do
          throw <| (diagnostic .resourceState
            "inconsistent ownership, slice intervals or outstanding loans at join").onLine rows[i]!.term
      else inputs := inputs.set! j (some state)

end LLVOS.LLO1.Linear
