module

public import LLVOS.Ownership.Basic

@[expose] public section

/-! A bijection between outstanding source handles and numeric sites. Track
    status as well as the loan. Two identical read loans still have two
    tickets, and closing a non-final contributor changes its status. -/

namespace LLVOS.Ownership.Tickets
open Verify

inductive Ticket where
  | task (v : Slice)
  | inputRead (v : Slice)
  | window (w : Window)
  | returned (w : Window)

def Ticket.loan : Ticket → Loan
  | .task v => ⟨v, .write⟩
  | .inputRead v => ⟨v, .read⟩
  | .window w | .returned w => ⟨w.view, w.right⟩

def ofBinding : Binding → Option (Nat × Ticket)
  | .inputRead i v _ => some (i, .inputRead v)
  | .pending i (.task v) _ => some (i, .task v)
  | .window i w => some (i, .window w)
  | .returned i w => some (i, .returned w)
  | _ => none

def ofSlot : Check.Slot → Option Ticket
  | .task v => some (.task v)
  | .inputRead v => some (.inputRead v)
  | .window w => some (.window w)
  | .returned w => some (.returned w)
  | _ => none

abbrev Names := String → Option (Nat × Ticket)
abbrev Sites := Nat → Option Ticket

def names (c : Context) : Names := fun k => (c.env.lookup k).bind ofBinding
def sites (env : Check.Env) : Sites := fun i => env.slots[i]?.bind ofSlot

/-- The inverse is only relevant at live sites. It records a unique source
    name for each, and accounts for every name with an outstanding loan. -/
def Match (n : Names) (s : Sites) : Prop :=
  ∃ key : Nat → String, ∀ a i q, n a = some (i, q) ↔ s i = some q ∧ a = key i

def put {α β : Type} [DecidableEq α] (f : α → β) (key : α) (v : β) : α → β :=
  fun k => if k = key then v else f k

def keep (group : Nat) : Ticket → Bool
  | .returned w => w.right.group? != some group
  | _ => true

def settle (s : Sites) (g : Nat) : Sites := fun i => (s i).filter (keep g)

/-- Exact updates to the loan projection of the site table. -/
def Change (s t : Sites) : Option Op → Prop
  | some (.memory (.startRead i v)) => s i = none ∧ t = put s i (some (.inputRead v))
  | some (.memory (.finishRead i _)) => t = put s i none
  | some (.memory (.launch i v ..)) | some (.memory (.stencil i v ..)) => s i = none ∧ t = put s i (some (.task v))
  | some (.memory (.borrow i w)) | some (.memory (.lend i w)) =>
    s i = none ∧ t = put s i (some (.window w))
  | some (.memory (.awaitTask i)) => t = put s i none
  | some (.memory (.close i commit)) | some (.memory (.reclaim i commit)) =>
    ∃ w, s i = some (.window w) ∧ t = if commit then
      w.right.group?.elim (put s i none) (Tickets.settle (put s i none))
      else put s i (some (.returned w))
  | _ => t = s

def Tracks (c d : Context) (op : Option Op) : Prop :=
  ∀ {s t}, Match (names c) s → Change s t op → Match (names d) t

variable {n : Names} {s t : Sites} {a : String} {i : Nat} {q : Ticket}
  {c d : Context} {op : Option Op}

theorem initial : Match (names Verify.initial.context) (sites {}) :=
  ⟨fun _ => "", by simp [names, sites, Verify.initial, Environment.lookup]⟩

theorem Match.site (h : Match n s) (found : n a = some (i, q)) : s i = some q := by
  obtain ⟨_, pairs⟩ := h
  exact ((pairs _ _ _).mp found).1

theorem Match.replace (h : Match n s) {old : Option Ticket}
    (prev : n a = old.map (i, ·)) (live : s i = old) (new : Option Ticket) :
    Match (put n a (new.map (i, ·))) (put s i new) := by
  obtain ⟨key, pairs⟩ := h
  refine ⟨put key i a, ?_⟩
  intro b j v
  by_cases eq : j = i
  · subst j
    by_cases same : b = a
    · subst b; cases new <;> simp [put]
    · have no : n b ≠ some (i, v) := by
        intro found
        obtain ⟨hit, keyB⟩ := (pairs _ _ _).mp found
        rw [← live, hit] at prev
        exact same (keyB.trans ((pairs _ _ _).mp prev).2.symm)
      simp [put, same, no]
  · by_cases same : b = a
    · subst b
      have no : n a ≠ some (j, v) := by
        cases old <;> simp [prev, Ne.symm eq]
      simp only [put, ↓reduceIte, ite_eq_right eq, ← pairs]
      cases new <;> simp [no, Ne.symm eq]
    · simp [put, same, eq, pairs]

theorem Match.settle (h : Match n s) (g : Nat) :
    Match (fun a => (n a).filter (fun p => keep g p.2)) (settle s g) := by
  obtain ⟨key, pairs⟩ := h
  refine ⟨key, fun a i q => ?_⟩
  simp [Tickets.settle, Option.filter_eq_some_iff, pairs, and_assoc, and_comm]

theorem names_set (c : Context) (a : String) (b : Binding) :
    names (c.set a b) = put (names c) a (ofBinding b) := by
  funext k
  simp only [names, put, lookup_set]
  split <;> rfl

theorem names_passive {b : Binding} (prior : names c a = none) (empty : ofBinding b = none) :
    names (c.set a b) = names c := by
  rw [names_set, empty]
  funext k
  by_cases e : k = a <;> simp [put, e, prior]

theorem Tracks.idle (eq : names d = names c)
    (same : ∀ s t, Change s t op → t = s) : Tracks c d op := by
  intro s t h step
  rw [eq, same s t step]
  exact h

theorem ofBinding_loan (b : Binding) :
    (ofBinding b).map (fun p => p.2.loan) = b.loan := by
  cases b <;> try rfl
  case pending _ token _ => cases token <;> rfl

theorem ofSlot_loan (b : Check.Slot) : (ofSlot b).map Ticket.loan = b.loan := by
  cases b <;> rfl

theorem held_iff {l : Loan} :
    Held c a l ↔ ∃ i q, names c a = some (i, q) ∧ q.loan = l := by
  have eq : (names c a).map (fun p => p.2.loan) = (c.env.lookup a).bind Binding.loan := by
    unfold names
    cases c.env.lookup a with
    | none => rfl
    | some b => exact ofBinding_loan b
  rw [Held, ← eq, Option.map_eq_some_iff]
  simp

theorem Match.issue (h : Match n s) (fresh : n a = none) (unused : s i = none) (q : Ticket) :
    Match (put n a (some (i, q))) (put s i (some q)) :=
  h.replace fresh unused (some q)

theorem Match.clear (h : Match n s) (old : n a = some (i, q)) :
    Match (put n a none) (put s i none) :=
  h.replace old (h.site old) none

theorem Match.close (h : Match n s) {w : Window} {commit : Bool}
    (old : n a = some (i, .window w)) (change : Change s t (some (.memory (.close i commit)))) :
    t = if commit then w.right.group?.elim (put s i none) (Tickets.settle (put s i none))
        else put s i (some (.returned w)) := by
  obtain ⟨other, e, step⟩ := change
  cases Ticket.window.inj (Option.some.inj (e.symm.trans (h.site old)))
  exact step

end LLVOS.Ownership.Tickets
