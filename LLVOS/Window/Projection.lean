module

public import LLVOS.Window.Control
public import LLVOS.Window.Source

@[expose] public section

namespace LLVOS.Window

open Storage
variable {S : FinSystem} {n : Nat} {d : Protocol.Direct S n} {ops : Array Op}

structure Projection (n : Nat) where
  transfers : List (Transfer n)
  controls : List Obligation
  deriving DecidableEq, Repr

def Schedule.project (s : Schedule d ops) (rank : Fin n) : Projection n :=
  ⟨s.movesAt rank, s.controls rank⟩

/-- Offline conformance for a whole family, including empty fibers.
    The production specializer checks compact certificates instead. -/
def Schedule.accepts (s : Schedule d ops) (family : Fin n → Projection n) : Bool :=
  (List.finRange n).all fun r => decide (family r = s.project r)

theorem Schedule.accepts_iff (s : Schedule d ops) (family : Fin n → Projection n) :
    s.accepts family = true ↔ ∀ r, family r = s.project r := by
  simp [accepts, List.all_eq_true]

theorem Schedule.accepted_agreement (s : Schedule d ops) (family : Fin n → Projection n)
    (ok : s.accepts family = true) (r : Fin n) :
    (family r).controls.map Obligation.call = s.rounds.map Round.call := by
  rw [(s.accepts_iff family).mp ok r]
  exact s.agreement r

theorem Schedule.accepted_fifo (s : Schedule d ops) (family : Fin n → Projection n)
    (ok : s.accepts family = true) (a b : Fin n) (ne : a ≠ b) :
    Transfer.outgoing (family a).transfers b = Transfer.incoming (family b).transfers a := by
  rw [funext ((s.accepts_iff family).mp ok)]
  exact s.fifo a b ne

/-- Reading just the owner's projection recovers the entire multiset
    defined by the source for that logical word. -/
theorem Schedule.accepted_delivery (s : Schedule d ops) (family : Fin n → Projection n)
    (ok : s.accepts family = true) (r : Fin n) (offset : Nat)
    {region total i : Nat} (size : extent (declarations ops) region = some total)
    (loc : (cells (shards d.placement.toHom total))[i]? = some (r.val, offset)) :
    ((family r).transfers.flatMap (Transfer.receive d region ops.size (r.val, offset))).Perm
      (logicalKeys ops (ids d) region i) := by
  rw [(s.accepts_iff family).mp ok r]
  exact s.source_delivery size loc

end LLVOS.Window
