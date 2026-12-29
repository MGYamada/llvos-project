module

public import Lean.Data.Json

@[expose] public section

/-! Host-side contract for a one-dimensional device entry. The slot,
    context and event IDs in offline plans are logical names, never handles.
    A Tile token orders operations inside the entry, not a host wait. -/

namespace LLVOS.Device
open Lean

def width : Nat := 256
def groups (count : Nat) : Nat := (count + width - 1) / width

structure Lane where
  block : Nat
  lane : Nat
  deriving DecidableEq

def Lane.offset (t : Lane) : Nat := t.block * width + t.lane

def Lane.active (t : Lane) (count : Nat) : Prop :=
  t.block < groups count ∧ t.lane < width ∧ t.offset < count

/-- Scope an event both to a stream and to the lifetime of the target.
    Serial numbers distinguish launches, including multiple spans of one task. -/
structure Stamp where
  rank : Nat
  deviceSlot : Nat
  context : Nat
  stream : Nat
  ticket : Nat
  region : Nat
  generation : Nat
  event : Nat
  deriving DecidableEq, FromJson, ToJson

structure Receipt where
  stamp : Stamp
  recorded : Bool
  completed : Bool
  visible : Bool
  mpiComplete : Bool
  deriving FromJson, ToJson

def Receipt.ready (r : Receipt) (expected : Stamp) : Bool :=
  decide (r.stamp = expected) && r.recorded && r.completed && r.visible && r.mpiComplete

/-- A successful wait consumes the pending event. A second wait has no
    event to consume. Failure is distinct from a successful empty state. -/
def join (pending : Option Stamp) (r : Receipt) : Except String (Option Stamp) := do
  let some expected := pending | throw "duplicate device completion"
  unless r.ready expected do
    throw s!"stale or incomplete device event {expected.event} for ticket {expected.ticket}"
  return none

theorem join_iff {pending : Option Stamp} {r : Receipt} {next : Option Stamp} :
    join pending r = .ok next ↔
      pending = some r.stamp ∧ r.recorded ∧ r.completed ∧ r.visible ∧ r.mpiComplete ∧ next = none := by
  cases pending with
  | none => simp [join, throw]
  | some s =>
    by_cases h : r.ready s = true
    · simp [Receipt.ready] at h
      obtain ⟨⟨⟨⟨eq, hr⟩, hc⟩, hv⟩, hm⟩ := h
      simp [join, Receipt.ready, eq, hr, hc, hv, hm, eq_comm, pure, Except.pure]
    · have invalid : ¬(s = r.stamp ∧ r.recorded ∧ r.completed ∧ r.visible ∧ r.mpiComplete) := by
        rintro ⟨rfl, hr, hc, hv, hm⟩
        exact h (by simp [Receipt.ready, hr, hc, hv, hm])
      simp [join, h, throw, bind, Except.bind, pure, Except.pure]
      grind

theorem join_once {pending next : Option Stamp} {r : Receipt} (ok : join pending r = .ok next)
    (other : Receipt) : join next other = .error "duplicate device completion" := by
  rw [(join_iff.mp ok).2.2.2.2.2]
  rfl

end LLVOS.Device
