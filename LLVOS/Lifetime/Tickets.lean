module

public import LLVOS.Lifetime.Ledger

@[expose] public section

/-! The World counts obligations. Give each one a name so that completing
    an unrelated ticket cannot discharge it. Logical close and physical
    release are separate, in particular for overlapping additive loans. -/

namespace LLVOS

def World.pending : World → Nat
  | .active k | .draining k => k
  | _ => 0

namespace Lifetime

def ticket (e : Record) : Key :=
  match e.kind with
  | "task" | "task-done" => .task e.handle
  | "window" | "closed-window" => .window e.handle
  | _ => .group e.handle

def ticketStep (ids : List Key) (k : Key) : Option Event → Option (List Key)
  | some .start => if k ∈ ids then none else some (k :: ids)
  | some .complete => if k ∈ ids then some (ids.erase k) else none
  | some .drain => if ids.isEmpty then some ids else none
  | _ => some ids

def tickets (ids : List Key) : List Record → Option (List Key)
  | [] => some ids
  | e :: es => (ticketStep ids (ticket e) (abstractEvent e)).bind fun next => tickets next es

theorem tickets_append (ids : List Key) (xs ys : List Record) :
    tickets ids (xs ++ ys) = (tickets ids xs).bind (fun ks => tickets ks ys) := by
  induction xs generalizing ids with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.cons_append, tickets]
    cases ticketStep ids (ticket e) (abstractEvent e) with
    | none => rfl
    | some ks => exact ih ks

private theorem world_count {w u : World} {e : Event} (step : w.step e = some u) :
    w.pending + (if e = .start then 1 else 0) = u.pending + (if e = .complete then 1 else 0) := by
  cases w with
  | active k | draining k =>
    cases k <;> cases e <;> simp [World.step] at step <;> subst u <;> rfl
  | _ => cases e <;> simp [World.step] at step <;> subst u <;> rfl

private theorem ticket_count {ids ks : List Key} {e : Event} {k : Key}
    (unique : ids.Nodup) (step : ticketStep ids k (some e) = some ks) :
    ks.Nodup ∧ ids.length + (if e = .start then 1 else 0) =
      ks.length + (if e = .complete then 1 else 0) := by
  cases e with
  | start =>
    simp [ticketStep] at step
    obtain ⟨fresh, rfl⟩ := step
    exact ⟨List.nodup_cons.mpr ⟨fresh, unique⟩, rfl⟩
  | complete =>
    simp [ticketStep] at step
    obtain ⟨mem, rfl⟩ := step
    refine ⟨List.Nodup.erase k unique, ?_⟩
    have pos := List.length_pos_of_mem mem
    simp [List.length_erase_of_mem mem]
    omega
  | drain =>
    simp [ticketStep] at step
    obtain ⟨rfl, rfl⟩ := step
    simp
  | _ => cases step; exact ⟨unique, rfl⟩

theorem tickets_count {ids ks : List Key} {w u : World} {xs : List Record}
    (unique : ids.Nodup) (aligned : w.pending = ids.length)
    (world : w.trace (xs.filterMap abstractEvent) = some u) (names : tickets ids xs = some ks) :
    ks.Nodup ∧ u.pending = ks.length := by
  induction xs generalizing ids w with
  | nil => cases world; cases names; exact ⟨unique, aligned⟩
  | cons e xs ih =>
    rw [List.filterMap_cons] at world
    rw [tickets] at names
    cases he : abstractEvent e with
    | none =>
      exact ih unique aligned (by simpa [he] using world) (by simpa [he, ticketStep] using names)
    | some a =>
      rw [he] at world names
      rw [World.trace] at world
      cases hs : w.step a with
      | none => simp [hs] at world
      | some v =>
        cases ht : ticketStep ids (ticket e) (some a) with
        | none => simp [ht] at names
        | some next =>
          have cnt := world_count hs
          obtain ⟨ok, size⟩ := ticket_count unique ht
          exact ih ok (w := v) (by omega) (by simpa [hs] using world) (by simpa [ht] using names)

end Lifetime
end LLVOS
