module

public import LLVOS.Lifetime.World

@[expose] public section

/-! Resource identities and their direct dependencies. A request keeps
    its exchange loan alive, a loan keeps its source field alive and
    a field keeps its runtime alive. Ordinary RMA and shared allocations
    have separate handles and epoch disciplines. -/

namespace LLVOS.Lifetime

inductive Key where
  | jit | workers | domain
  | field (id : Nat)
  | group (ticket : Nat)
  | job (ticket pid : Nat)
  | reader (ticket : Nat)
  | request (ticket slot : Nat)
  | fpBuffers (dest stride : Nat)
  | fpRequest (dest stride slot : Nat)
  | arena (region : Nat)
  | mapping (region : Nat)
  | lock (region : Nat)
  | inputRead (ticket : Nat)
  | task (ticket : Nat)
  | window (handle : Nat)
  | rma (handle : Nat)
  | fence (handle : Nat)
  deriving DecidableEq, Repr

structure Lease where
  key : Key
  needs : List Key
  deriving DecidableEq, Repr

inductive Change where
  | take (key : Key) (needs : List Key)
  | give (key : Key)
  | use (key : Key)
  | drain
  | finalize (jit : Bool)
  | invalid
  deriving DecidableEq, Repr

abbrev Ledger := List Lease

def keys (s : Ledger) := s.map Lease.key

/-- Resources permitted when user code returns. Field destruction, pool
    joins and communicator teardown occur in the drain phase. -/
def canDrain : Key → Bool
  | .jit | .domain | .workers | .field _ => true
  | _ => false

def retained (jit : Bool) : Ledger := if jit then [⟨.jit, []⟩] else []

/-- Scan leases directly. Rebuilding `keys` at each membership query and
    deciding bounded quantifiers recursively is costly for request arrays. -/
def live (s : Ledger) (k : Key) : Bool := s.any (·.key == k)

theorem live_iff (s : Ledger) (k : Key) : live s k = true ↔ k ∈ keys s := by
  simp [live, keys, List.mem_map]

def canTake (s : Ledger) (k : Key) (deps : List Key) : Bool :=
  !live s k && deps.all (live s)

def canGive (s : Ledger) (k : Key) : Bool :=
  live s k && s.all fun x => !x.needs.contains k

theorem canTake_iff (s : Ledger) (k : Key) (deps : List Key) :
    canTake s k deps = true ↔ k ∉ keys s ∧ (∀ d ∈ deps, d ∈ keys s) := by
  simp [canTake, Bool.eq_false_iff, live_iff]

theorem canGive_iff (s : Ledger) (k : Key) :
    canGive s k = true ↔ k ∈ keys s ∧ (∀ x ∈ s, k ∉ x.needs) := by
  simp [canGive, Bool.eq_false_iff, live_iff]

def advance (s : Ledger) : Change → Option Ledger
  | .take k deps =>
    if canTake s k deps then some (⟨k, deps⟩ :: s) else none
  | .give k =>
    if canGive s k then some (s.filter (·.key != k)) else none
  | .use k => if live s k then some s else none
  | .drain => if (keys s).all canDrain then some s else none
  | .finalize jit => if s = retained jit then some s else none
  | .invalid => none

def replay (s : Ledger) : List Change → Option Ledger
  | [] => some s
  | x :: xs => (advance s x).bind fun t => replay t xs

theorem replay_append (s : Ledger) (xs ys : List Change) :
    replay s (xs ++ ys) = (replay s xs).bind (fun t => replay t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, replay]
    cases advance s x with
    | none => rfl
    | some t => exact ih t

structure Sound (s : Ledger) : Prop where
  unique : (keys s).Nodup
  live : ∀ l ∈ s, ∀ d ∈ l.needs, d ∈ keys s

theorem empty_sound : Sound [] := by constructor <;> simp [keys]

private theorem keys_filter (s : Ledger) (k : Key) :
    keys (s.filter (·.key != k)) = (keys s).filter (· != k) := by
  simp [keys, List.filter_map, Function.comp_def]

theorem Sound.advance {s t : Ledger} (h : Sound s) {x : Change}
    (ok : Lifetime.advance s x = some t) : Sound t := by
  cases x with
  | take k deps =>
    simp only [Lifetime.advance, canTake_iff] at ok
    split at ok
    · rename_i use
      cases ok
      refine ⟨List.nodup_cons.mpr ⟨use.1, h.unique⟩, ?_⟩
      intro l hl d hd
      apply List.mem_cons_of_mem
      rcases List.mem_cons.mp hl with rfl | hl
      · exact use.2 d hd
      · exact h.live _ hl _ hd
    · contradiction
  | give k =>
    simp only [Lifetime.advance, canGive_iff] at ok
    split at ok
    · rename_i use
      cases ok
      constructor
      · rw [keys_filter]
        exact h.unique.filter _
      · intro l hl d hd
        have old := (List.mem_filter.mp hl).1
        rw [keys_filter]
        exact List.mem_filter.mpr ⟨h.live l old d hd, bne_iff_ne.mpr fun eq => use.2 l old (eq ▸ hd)⟩
    · contradiction
  | invalid => contradiction
  | _ => rw [Lifetime.advance] at ok; split at ok <;> cases ok; exact h

theorem Sound.replay {s t : Ledger} (h : Sound s) {xs : List Change}
    (ok : Lifetime.replay s xs = some t) : Sound t := by
  induction xs generalizing s with
  | nil => cases ok; exact h
  | cons x xs ih =>
    rw [Lifetime.replay] at ok
    cases hx : Lifetime.advance s x with
    | none => simp [hx] at ok
    | some u => exact ih (h.advance hx) (by simpa [hx] using ok)

/-- A valid completed run admits a well-formed state at every cut.
    This supports reasoning about individual interleavings without
    assigning wall-clock times to different ranks. -/
theorem prefix_sound {pre rest : List Change} (ok : replay [] (pre ++ rest) = some []) :
    ∃ s, replay [] pre = some s ∧ Sound s ∧ replay s rest = some [] := by
  rw [replay_append] at ok
  cases hp : replay [] pre with
  | none => simp [hp] at ok
  | some s => exact ⟨s, rfl, empty_sound.replay hp, by simpa [hp] using ok⟩

theorem at_change {pre post : List Change} {x : Change}
    (ok : replay [] (pre ++ x :: post) = some []) :
    ∃ s t, replay [] pre = some s ∧ Sound s ∧ advance s x = some t ∧ replay t post = some [] := by
  obtain ⟨s, run, sound, rest⟩ := prefix_sound ok
  rw [replay] at rest
  cases hx : advance s x with
  | none => simp [hx] at rest
  | some t => exact ⟨s, t, run, sound, hx, by simpa [hx] using rest⟩

theorem release_safe {pre post : List Change} {k : Key}
    (ok : replay [] (pre ++ .give k :: post) = some []) :
    ∃ s, replay [] pre = some s ∧ k ∈ keys s ∧ ∀ x ∈ s, k ∉ x.needs := by
  obtain ⟨s, _, run, _, hs, _⟩ := at_change ok
  simp only [advance, canGive_iff] at hs
  split at hs
  · exact ⟨s, run, by assumption⟩
  · contradiction

theorem at_finalize {pre post : List Change} {jit : Bool}
    (ok : replay [] (pre ++ .finalize jit :: post) = some []) :
    replay [] pre = some (retained jit) := by
  obtain ⟨s, _, run, _, hs, _⟩ := at_change ok
  rw [advance] at hs
  split at hs
  · exact run.trans (congrArg some (by assumption))
  · contradiction

def takeKey : Change → Option Key
  | .take k _ => some k
  | _ => none

def giveKey : Change → Option Key
  | .give k => some k
  | _ => none

private theorem change_count {s t : Ledger} (sound : Sound s) {x : Change}
    (ok : advance s x = some t) (key : Key) :
    (keys s).count key + ([x].filterMap takeKey).count key =
      (keys t).count key + ([x].filterMap giveKey).count key := by
  cases x with
  | take k deps =>
    rw [advance] at ok
    split at ok
    · cases ok
      change (keys s).count key + [k].count key = (k :: keys s).count key + 0
      simp [List.count_cons]
    · contradiction
  | give k =>
    simp only [advance, canGive_iff] at ok
    split at ok
    · rename_i freed
      cases ok
      rw [keys_filter]
      by_cases he : key = k
      · subst key
        rw [sound.unique.count]
        simp [freed.1, giveKey, takeKey, List.count_eq_zero_of_not_mem]
      · rw [List.count_filter (a := key) (p := (· != k)) (bne_iff_ne.mpr he)]
        change (keys s).count key + 0 = (keys s).count key + [k].count key
        simp [Ne.symm he]
    · contradiction
  | invalid => contradiction
  | _ => rw [advance] at ok; split at ok <;> cases ok; rfl

theorem Sound.balance {s t : Ledger} (sound : Sound s) {xs : List Change}
    (ok : Lifetime.replay s xs = some t) (key : Key) :
    (keys s).count key + (xs.filterMap takeKey).count key =
      (keys t).count key + (xs.filterMap giveKey).count key := by
  induction xs generalizing s with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [Lifetime.replay] at ok
    cases hx : Lifetime.advance s x with
    | none => simp [hx] at ok
    | some u =>
      have one := change_count sound hx key
      have rest := ih (sound.advance hx) (by simpa [hx] using ok)
      rw [show x :: xs = [x] ++ xs by rfl, List.filterMap_append, List.filterMap_append,
        List.count_append, List.count_append]
      omega

/-- The conservation law applies separately to each identity, including
    the slots of each request vector. A repeated epoch reuses its handle
    only after release. -/
theorem balanced {xs : List Change} (ok : replay [] xs = some []) (key : Key) :
    (xs.filterMap takeKey).count key = (xs.filterMap giveKey).count key := by
  simpa [keys] using empty_sound.balance ok key

theorem at_drain {pre post : List Change}
    (ok : replay [] (pre ++ .drain :: post) = some []) :
    ∃ s, replay [] pre = some s ∧ ∀ k ∈ keys s, canDrain k = true := by
  obtain ⟨s, _, run, _, hs, _⟩ := at_change ok
  rw [advance] at hs
  split at hs
  · exact ⟨s, run, List.all_eq_true.mp (by assumption)⟩
  · contradiction

end LLVOS.Lifetime
