module

public import LLVOS.Window.Epoch

public section

/-! Collect handle lifetimes while emitting storage commands. A return
    preserves the pending additive loan. The last return seals an epoch in
    increasing window ID order, as in the native ordered map. -/

namespace LLVOS.Window

variable {S : FinSystem} {n : Nat} {d : Protocol.Direct S n}

structure Active (d : Protocol.Direct S n) where
  id : Nat
  window : Window
  plan : Plan d window
  opened : Nat
  sitesRev : List Nat := []

structure Builder (d : Protocol.Direct S n) where
  active : List (Active d) := []
  returned : List (Handle d) := []
  epochsRev : List (Epoch d) := []

namespace Builder

def start (t : Builder d) (i id : Nat) {w : Window} (plan : Plan d w) : Builder d :=
  { t with active := {id, window := w, plan, opened := i} :: t.active }

def issue (t : Builder d) (i id : Nat) : Builder d :=
  { t with active := t.active.map fun b =>
      if b.id == id then { b with sitesRev := i :: b.sitesRev } else b }

def close (t : Builder d) (i id : Nat) (commit : Bool) : Except String (Builder d) := do
  let some b := t.active.find? (·.id == id) | throw s!"window {id} is not open"
  let active := t.active.filter (·.id != id)
  let h : Handle d := ⟨id, b.window, b.plan, b.opened, b.sitesRev.reverse, i⟩
  let returned := h :: t.returned
  if !commit then return { t with active, returned }
  let (ready, waiting) := returned.partition (·.group == h.group)
  let epoch : Epoch d := ⟨h.group, h.window.view.region, i, ready.mergeSort (·.id ≤ ·.id)⟩
  return ⟨active, waiting, epoch :: t.epochsRev⟩

def finish (t : Builder d) (ops : Array Op) : Except String (Schedule d ops) := do
  unless t.active.isEmpty && t.returned.isEmpty do throw "incomplete window epoch"
  Schedule.check ops t.epochsRev.reverse

end Builder
end LLVOS.Window
