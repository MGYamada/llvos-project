module

public import LLVOS.Ownership.Allocation
public import LLVOS.Ownership.Tickets

@[expose] public section

/-! Continuity of obligations between adjacent source states. Pairwise
    exclusion alone would not detect a checker that forgets a loan early. -/

namespace LLVOS.Ownership
open Verify Tickets

def Protected : Binding → Prop
  | .consumed | .field _ _ .released | .pending _ (.task _) _
  | .inputRead .. | .window .. | .returned .. => True
  | _ => False

/-- No other open member of this epoch remains. -/
def Last (c : Context) (closing : String) (group : Nat) : Prop :=
  ∀ {other id w}, other ≠ closing → c.env.lookup other = some (.window id w) →
    w.right.group? ≠ some group

/-- The only legal changes to a protected binding. A non-final close
    invalidates its handle but retains exactly the same range and mode. -/
inductive Discharge (c : Context) : String → Binding → Option Op → Binding → Prop
  | finishRead {name id v job} (waited : c.env.lookup job = some .consumed) :
      Discharge c name (.inputRead id v job) (some (.memory (.finishRead id v.region))) .consumed
  | await {name id v dst} : Discharge c name (.pending id (.task v) dst)
      (some (.memory (.awaitTask id))) .consumed
  | close {name id w} (ordinary : w.right.group? = none) :
      Discharge c name (.window id w) (some (.memory (.close id true))) .consumed
  | defer {name id w g} (add : w.right.group? = some g) :
      Discharge c name (.window id w) (some (.memory (.close id false))) (.returned id w)
  | last {name id w g} (add : w.right.group? = some g) (final : Last c name g) :
      Discharge c name (.window id w) (some (.memory (.close id true))) .consumed
  | commit {name id w g key handle other}
      (add : w.right.group? = some g) (opened : c.env.lookup key = some (.window handle other))
      (group : other.right.group? = some g) (final : Last c key g) :
      Discharge c name (.returned id w) (some (.memory (.close handle true))) .consumed

def Retained (c t : Context) (op : Option Op) : Prop :=
  ∀ {k b}, c.env.lookup k = some b → Protected b →
    t.env.lookup k = some b ∨ ∃ after, t.env.lookup k = some after ∧ Discharge c k b op after

/-- The numeric operator must name the same owner, slice, loan and ticket
    as its source step. The numeric image can forget split and merge. -/
def Issued (c t : Context) : Option Op → Prop
  | some (.memory (.alloc v)) =>
    v.region = c.next ∧ t.next = c.next + 1 ∧ ∃ k, Owner t k v
  | some (.memory (.free id)) =>
    ∃ k v, Owner c k v ∧ v.region = id ∧ v.first = 0 ∧ v.count = v.total ∧
      c.available ⟨v, .write⟩ = .ok () ∧ t.env.lookup k = some .consumed
  | some (.memory (.startRead id v)) =>
    id = c.next ∧ t.next = c.next + 1 ∧ c.available ⟨v, .read⟩ = .ok () ∧
      ∃ k j job, Owner c k v ∧ t.env.lookup j = some (.inputRead id v job)
  | some (.memory (.launch id v ..)) | some (.memory (.stencil id v ..)) =>
    id = c.next ∧ t.next = c.next + 1 ∧ c.available ⟨v, .write⟩ = .ok () ∧
      ∃ k j, Owner c k v ∧ t.env.lookup j = some (.pending id (.task v) .writer)
  | some (.memory (.shardSum v _)) => (∃ k, Owner c k v) ∧ c.available ⟨v, .read⟩ = .ok ()
  | some (.memory (.shardFill v _)) => (∃ k, Owner c k v) ∧ c.available ⟨v, .write⟩ = .ok ()
  | some (.memory (.borrow id w)) =>
    id = c.next ∧ t.next = c.next + 1 ∧ c.available ⟨w.view, w.right⟩ = .ok () ∧
      ∃ k v j, Owner c k v ∧ Within w.view v ∧ t.env.lookup j = some (.window id w)
  | _ => True

def post (m : Heap) (op : Option Op) := op.elim m (update m)

structure Preserves (c t : Context) (op : Option Op) : Prop where
  next : c.next ≤ t.next
  retained : Retained c t op
  issued : Issued c t op
  safe : ∀ {m}, Safe c m → Safe t (post m op)
  tracks : Tracks c t op

def Keeps (c t : Context) : Prop :=
  ∀ {k b}, c.env.lookup k = some b → Protected b → t.env.lookup k = some b

structure Frame (c t : Context) : Prop where
  next : c.next ≤ t.next
  keeps : Keeps c t
  safe : ∀ {m}, Safe c m → Safe t m
  unchanged : names t = names c

variable {c t u : Context} {a k : String} {b : Binding} {op : Option Op}

theorem Keeps.retained (h : Keeps c t) : Retained c t op :=
  fun old p => .inl (h old p)

theorem Frame.trans (h : Frame c t) (g : Frame t u) : Frame c u :=
  ⟨Nat.le_trans h.next g.next, fun old p => g.keeps (h.keeps old p) p,
    fun ok => g.safe (h.safe ok), g.unchanged.trans h.unchanged⟩

theorem Frame.preserves (h : Frame c t) (issue : Issued c t op)
    (same : ∀ m, post m op = m) (idle : ∀ s t, Change s t op → t = s) : Preserves c t op :=
  ⟨h.next, Keeps.retained h.keeps, issue, fun valid => by rw [same]; exact h.safe valid,
    Tracks.idle h.unchanged idle⟩

theorem Frame.clock (env : t.env = c.env) (next : c.next ≤ t.next) : Frame c t :=
  ⟨next, fun old _ => by rw [env]; exact old, fun h => h.clock env next, by funext k; simp [names, env]⟩

theorem Frame.refl (c : Context) : Frame c c := .clock rfl (Nat.le_refl _)

/-- Recording the scalar type of the next site leaves all loans and tickets intact. -/
theorem Frame.withType (c : Context) (ty : ScalarType) : Frame c (c.withType ty) :=
  .clock rfl (Nat.le_refl _)

theorem unused_ne (missing : c.env.lookup a = none) (old : c.env.lookup k = some b) :
    k ≠ a := by rintro rfl; rw [old] at missing; contradiction

theorem owner_ne {v} (own : Owner c a v) (old : c.env.lookup k = some b) (p : Protected b) :
    k ≠ a := by
  rintro rfl
  have eq := Option.some.inj (old.symm.trans own)
  subst b
  exact p

theorem keeps_fresh (missing : c.env.lookup a = none) (x : Binding) : Keeps c (c.set a x) := by
  intro k b old _
  rw [lookup_set, ite_eq_right (unused_ne missing old), old]

theorem Frame.passive {val : Binding} (missing : c.env.lookup a = none)
    (new : ∀ v, val ≠ .view v) (plain : val.loan = .none) : Frame c (c.set a val) := by
  refine ⟨Nat.le_refl _, keeps_fresh missing val, fun h => h.drop (no_owner missing) new plain,
    names_passive (by simp [names, missing]) ?_⟩
  rw [← ofBinding_loan] at plain
  simpa using plain

theorem Frame.consume (old : c.env.lookup a = some b)
    (notView : ∀ v, b ≠ .view v) (notProtected : ¬Protected b) :
    Frame c (c.set a .consumed) := by
  refine ⟨Nat.le_refl _, ?_, fun h => h.drop ?_ (by simp) rfl, names_passive ?_ rfl⟩
  · intro k x hx p
    rw [lookup_set]
    split
    next eq =>
      subst k
      exact (notProtected (Option.some.inj (hx.symm.trans old) ▸ p)).elim
    · exact hx
  · intro v own
    exact notView v (Option.some.inj (old.symm.trans own))
  · simp [names, old]
    cases b <;> try rfl
    case pending _ token _ => cases token <;> first | rfl | exact notProtected.elim trivial
    all_goals exact (notProtected trivial).elim

theorem bind_ok {ε α β : Type} {e : Except ε α} {f : α → Except ε β} {v : β} :
    (e >>= f) = .ok v ↔ ∃ y, e = .ok y ∧ f y = .ok v := by
  cases e <;> simp [Bind.bind, Except.bind]

theorem pure_ok {ε α : Type} {a b : α} :
    (pure a : Except ε α) = .ok b ↔ a = b := (Except.ok.injEq ..).to_iff

end LLVOS.Ownership
