module

public import LLVOS.Ownership.Numeric

public section

namespace LLVOS.Ownership.Numeric
open Check
open Tickets (sites ofSlot Change)

variable {env env' : Env} {m : Heap} {i : Nat} {p : Program}

private theorem Sound.access (h : Sound env m) {act : Action}
    (ok : Check.access env i act = .ok env') : Sound env' m ∧ sites env' = sites env := by
  obtain ⟨⟨d, a⟩, f, ok⟩ := bind_ok.mp ok
  have live : env.slots[i]? = some (.field d a) := by
    unfold field at f
    split at f <;> try contradiction
    next d' a' atI =>
      split at f <;> try contradiction
      cases f
      exact atI
  dsimp only at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨h.replace live rfl (by simp [Slot.loan]), sites_same live rfl⟩

private theorem Sound.clear (h : Sound env m) {b : Slot} (missing : m i = none)
    (no : allocation b = none) (none : b.loan = .none) : Sound (env.set! i b) m := by
  apply h.frame
  · funext j
    by_cases eq : i = j
    · subst j
      rw [h.regions_eq, missing]
      simp only [regions, Env.set!, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, ↓reduceIte]
      split <;> simp [no]
    · simp [regions, Env.set!, Array.set!_eq_setIfInBounds, eq]
  · intro j x held
    simp only [HeldAt, Env.set!, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at held
    split at held
    · split at held <;> simp [none] at held
    · exact held

private theorem Sound.settle (h : Sound env m) (g : Nat) :
    Sound (env.settle g) m := by
  apply h.frame
  · funext j
    simp only [regions, lookup_settle]
    cases env.slots[j]? with
    | none => rfl
    | some s => cases s <;> simp [settled]; split <;> rfl
  · intro j x
    simp only [HeldAt, lookup_settle]
    cases env.slots[j]? with
    | none => simp
    | some s => cases s <;> simp [settled]; split <;> simp [Slot.loan]

private theorem open_window {w kernel} (ok : Check.window env i kernel = .ok w) :
    env.slots[i]? = some (.window w) := by
  unfold Check.window at ok
  split at ok <;> try contradiction
  next atI =>
    split at ok <;> try contradiction
    cases ok; exact atI

private theorem Sound.close (h : Sound env m) {commit kernel}
    (ok : Check.close env i commit kernel = .ok env') :
    Sound env' m ∧ Change (sites env) (sites env') (some (.memory (.close i commit))) := by
  obtain ⟨w, win, ok⟩ := bind_ok.mp ok
  have live := open_window win
  have drop : Sound (env.set! i .consumed) m :=
    h.replace live rfl (by simp [Slot.loan])
  have hit : sites env i = some (.window w) := by simp [sites, live, ofSlot]
  dsimp only at ok
  split at ok
  next group member =>
    split at ok <;> try contradiction
    split at ok
    next notLast =>
      cases ok
      refine ⟨h.replace live rfl (by simp [Slot.loan]), w, hit, ?_⟩
      have deferred : commit = false := by cases commit <;> simp_all
      rw [deferred]
      exact sites_set live (.returned w)
    next last =>
      cases ok
      refine ⟨drop.settle group, w, hit, ?_⟩
      have final : commit = true := by cases commit <;> simp_all
      rw [final, member]
      refine (sites_settle (env.set! i .consumed) group).trans ?_
      rw [sites_set live]
      rfl
  next ordinary =>
    split at ok <;> try contradiction
    next committed =>
      cases ok
      refine ⟨drop, w, hit, ?_⟩
      have no : w.right.group? = none := by
        cases hg : w.right.group? with
        | none => rfl
        | some g => exact (ordinary g hg).elim
      rw [committed, no, sites_set live]
      rfl

/-- The required permission in the pre-state. Every Window access names
    an open ticket of the right mode. A returned ticket cannot perform I/O. -/
@[expose] def Granted (env : Env) : Op → Prop
  | .memory (.launch _ v ..) => Admits env ⟨v, .write⟩
  | .memory (.shardSum v _) => Admits env ⟨v, .read⟩
  | .memory (.shardFill v _) => Admits env ⟨v, .write⟩
  | .memory (.startRead _ v) => Admits env ⟨v, .read⟩
  | .memory (.stencil id v src _) => Admits env ⟨v, .write⟩ ∧
    ∃ x, env.slots[id-1]? = some (.inputRead x) ∧ x.region = src
  | .memory (.finishRead id _) =>
    (∃ x, env.slots[id]? = some (.inputRead x)) ∧ env.slots[id+1]? = some .consumed
  | .memory (.borrow _ w) | .memory (.lend _ w) => Admits env ⟨w.view, w.right⟩
  | .memory (.dispatch i k _) => kernelReady env i k = true
  | .memory (.sum i _) | .memory (.maximum i _) => ∃ w, env.slots[i]? = some (.window w) ∧ w.right = .read
  | .memory (.put i _) => ∃ w, env.slots[i]? = some (.window w) ∧ w.right = .write
  | .memory (.add i users _) =>
    ∃ w g, env.slots[i]? = some (.window w) ∧ w.right = .accumulate g ∧ w.user = users
  | .memory (.awaitTask i) => ∃ v, env.slots[i]? = some (.task v)
  | .memory (.close i _) | .memory (.reclaim i _) => ∃ w, env.slots[i]? = some (.window w)
  | .memory (.free i) => ∃ n shared, Admits env ⟨⟨i, n, 0, n, shared, none⟩, .write⟩
  | _ => True

theorem Sound.memory (h : Sound env m) {a : MemoryOp}
    (ok : Check.memory p env a = .ok env') :
    Sound env' (update m (.memory a)) ∧ Granted env (.memory a) ∧
      Change (sites env) (sites env') (some (.memory a)) := by
  cases a with
  | alloc v =>
    rw [Check.memory] at ok
    split at ok <;> try contradiction
    exact ⟨h.alloc ok, trivial, sites_passive ok rfl⟩
  | launch id v k value =>
    rw [Check.memory] at ok
    split at ok <;> try contradiction
    obtain ⟨_, held, ok⟩ := bind_ok.mp ok
    have issued := sites_fresh ok
    obtain ⟨_, rfl⟩ := fresh_ok ok
    have granted := reserve_ok held
    exact ⟨h.push rfl (by simpa [Slot.loan] using granted), granted, issued⟩
  | startRead id v =>
    rw [Check.memory] at ok
    split at ok <;> try contradiction
    obtain ⟨_, held, ok⟩ := bind_ok.mp ok
    have issued := sites_fresh ok
    obtain ⟨_, rfl⟩ := fresh_ok ok
    have granted := reserve_ok held
    exact ⟨h.push rfl (by simpa [Slot.loan] using granted), granted, issued⟩
  | stencil id v src k =>
    rw [Check.memory] at ok
    split at ok <;> try contradiction
    next x read =>
      split at ok <;> try contradiction
      next shape =>
        obtain ⟨_, held, ok⟩ := bind_ok.mp ok
        have issued := sites_fresh ok
        obtain ⟨_, rfl⟩ := fresh_ok ok
        have granted := reserve_ok held
        simp only [Bool.and_eq_true, beq_iff_eq] at shape
        exact ⟨h.push rfl (by simpa [Slot.loan] using granted), ⟨granted, x, read, shape.1.1.1.2⟩, issued⟩
  | finishRead id region =>
    rw [Check.memory] at ok
    split at ok <;> try contradiction
    next v live =>
      split at ok <;> try contradiction
      next waited =>
        split at ok <;> try contradiction
        cases ok
        exact ⟨h.replace live rfl (by simp [Slot.loan]), ⟨⟨v, live⟩, waited⟩, sites_set live .consumed⟩
  | awaitTask id =>
    rw [Check.memory] at ok
    split at ok <;> try contradiction
    next live =>
      cases ok
      exact ⟨h.replace live rfl (by simp [Slot.loan]), ⟨_, live⟩, sites_set live .consumed⟩
  | borrow id w =>
    simp only [Check.memory, bind_ok] at ok
    obtain ⟨_, _, _, _, _, held, ok⟩ := ok
    have granted := reserve_ok held
    have done_ : fresh env id (.window w) = .ok env' := by
      split at ok
      · split at ok <;> first | exact ok | contradiction
      · exact ok
    have issued := sites_fresh done_
    obtain ⟨_, rfl⟩ := fresh_ok done_
    exact ⟨h.push rfl (by simpa [Slot.loan] using granted), granted, issued⟩
  | shardSum v dest =>
    obtain ⟨_, held, fresh⟩ := bind_ok.mp ok
    exact ⟨h.passive fresh rfl rfl, reserve_ok held, sites_passive fresh rfl⟩
  | shardFill v src =>
    obtain ⟨_, _, ok⟩ := bind_ok.mp ok
    split at ok <;> try contradiction
    obtain ⟨_, held, ok⟩ := bind_ok.mp ok
    cases ok
    exact ⟨h, reserve_ok held, rfl⟩
  | sum id dest | maximum id dest =>
    obtain ⟨w, win, ok⟩ := bind_ok.mp ok
    split at ok <;> try contradiction
    next mode =>
      exact ⟨h.passive ok rfl rfl, ⟨w, open_window win, beq_iff_eq.mp mode⟩, sites_passive ok rfl⟩
  | put id x =>
    obtain ⟨w, win, ok⟩ := bind_ok.mp ok
    split at ok <;> try contradiction
    next mode =>
      cases ok
      exact ⟨h, ⟨w, open_window win, beq_iff_eq.mp mode⟩, rfl⟩
  | add id users value =>
    obtain ⟨w, win, ok⟩ := bind_ok.mp ok
    split at ok <;> try contradiction
    next mode =>
      obtain ⟨_, _, done_⟩ := bind_ok.mp ok
      cases done_
      obtain ⟨group, who⟩ := Bool.and_eq_true_iff.mp mode
      obtain ⟨g, eq⟩ : ∃ g, w.right = .accumulate g := by
        cases e : w.right <;> simp [e, CoTangent.Borrow.group?] at group ⊢
      exact ⟨h, ⟨w, g, open_window win, eq, beq_iff_eq.mp who⟩, rfl⟩
  | lend id w =>
    rw [Check.memory] at ok
    split at ok <;> try contradiction
    obtain ⟨_, held, ok⟩ := bind_ok.mp ok
    have granted := reserve_ok held
    have done_ : fresh env id (.window w) = .ok env' := by
      split at ok
      · split at ok <;> first | exact ok | contradiction
      · exact ok
    have issued := sites_fresh done_
    obtain ⟨_, rfl⟩ := fresh_ok done_
    exact ⟨h.push rfl (by simpa [Slot.loan] using granted), granted, issued⟩
  | dispatch id k arg =>
    rw [Check.memory] at ok
    split at ok <;> try contradiction
    next ready =>
      cases ok
      exact ⟨h, ready, rfl⟩
  | close id commit | reclaim id commit =>
    obtain ⟨closed, changed⟩ := h.close ok
    obtain ⟨w, win, _⟩ := bind_ok.mp ok
    exact ⟨closed, ⟨w, open_window win⟩, changed⟩
  | free id =>
    rw [Check.memory] at ok
    split at ok <;> try contradiction
    next live =>
      obtain ⟨_, held, ok⟩ := bind_ok.mp ok
      cases ok
      exact ⟨h.free live held, ⟨_, _, reserve_ok held⟩, sites_same live rfl⟩

private theorem clear_sites {b : Slot} (unused : sites env i = none)
    (passive : ofSlot b = none) : sites (env.set! i b) = sites env := by
  funext j
  by_cases eq : i = j
  · subst j
    rw [unused]
    simp only [sites, Env.set!, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, ↓reduceIte]
    split <;> simp [passive]
  · simp [sites, Env.set!, Array.set!_eq_setIfInBounds, eq]

private theorem Sound.wait (h : Sound env m) {members dest}
    (ok : step p env (.wait i members dest) = .ok env') :
    Sound env' m ∧ sites env' = sites env := by
  rw [step] at ok
  have done_ {u : Env} (before : Sound u m) (same : sites u = sites env)
      (missing : m i = none) (idle : sites env i = none)
      (finish : (do
        if let some id := dest then
          unless id == i do throw "wait result must use its own ticket"
          return u.set! i (.field members .owned)
        return u.set! i .consumed : Except String Env) = .ok env') :
      Sound env' m ∧ sites env' = sites env := by
    rw [← same] at idle
    split at finish
    · dsimp only at finish
      split at finish <;> try contradiction
      cases finish
      exact ⟨before.clear missing rfl rfl, (clear_sites idle (b := _) rfl).trans same⟩
    · cases finish
      exact ⟨before.clear missing rfl rfl, (clear_sites idle (b := _) rfl).trans same⟩
  split at ok <;> try contradiction
  next t old =>
    dsimp only at ok
    split at ok <;> try contradiction
    exact done_ h rfl (by rw [← h.regions_eq]; simp [regions, old, allocation])
      (by simp [sites, old, ofSlot]) ok
  next src old =>
    dsimp only at ok
    split at ok <;> try contradiction
    obtain ⟨u, read, finish⟩ := bind_ok.mp ok
    exact done_ (h.access read).1 (h.access read).2
      (by rw [← h.regions_eq]; simp [regions, old, allocation]) (by simp [sites, old, ofSlot]) finish

theorem Sound.transition (h : Sound env m) {o : Op} (ok : Check.step p env o = .ok env') :
    Sound env' (update m o) ∧ Granted env o ∧ Change (sites env) (sites env') (some o) := by
  cases o with
  | memory a => exact h.memory ok
  | wait => exact ⟨(h.wait ok).1, trivial, (h.wait ok).2⟩
  | spawn =>
    rw [Check.step] at ok
    split at ok <;> try contradiction
    simp only [bind_ok] at ok
    obtain ⟨_, _, _, _, ok⟩ := ok
    exact ⟨h.passive ok rfl rfl, trivial, sites_passive ok rfl⟩
  | exchange =>
    rw [Check.step] at ok
    split at ok <;> try contradiction
    obtain ⟨_, _, ok⟩ := bind_ok.mp ok
    split at ok <;> try contradiction
    obtain ⟨_, read, ok⟩ := bind_ok.mp ok
    exact ⟨(h.access read).1.passive ok rfl rfl, trivial,
      (sites_passive ok rfl).trans (h.access read).2⟩
  | fieldAdd | fpField =>
    obtain ⟨_, _, ok⟩ := bind_ok.mp ok
    obtain ⟨_, _, ok⟩ := bind_ok.mp ok
    split at ok <;> try contradiction
    exact ⟨h.passive ok rfl rfl, trivial, sites_passive ok rfl⟩
  | reduce | fpReduce | reduceMax | broadcast =>
    obtain ⟨_, _, ok⟩ := bind_ok.mp ok
    split at ok <;> try contradiction
    exact ⟨h.passive ok rfl rfl, trivial, sites_passive ok rfl⟩
  | print =>
    obtain ⟨_, _, ok⟩ := bind_ok.mp ok
    cases ok
    exact ⟨h, trivial, rfl⟩
  | release => exact ⟨(h.access ok).1, trivial, (h.access ok).2⟩

theorem Sound.step (h : Sound env m) {o : Op} (ok : Check.step p env o = .ok env') :
    Sound env' (update m o) ∧ Granted env o :=
  ⟨(h.transition ok).1, (h.transition ok).2.1⟩

theorem Sound.run (h : Sound env m) {ops : List Op}
    (ok : Check.run p env i ops = .ok env') :
    Sound env' (ops.foldl update m) := by
  induction ops generalizing env i m with
  | nil => cases ok; exact h
  | cons o ops ih =>
    rw [Check.run] at ok
    split at ok <;> try contradiction
    next after one => exact ih (h.step one).1 ok

theorem cut {xs ys : List Op} (ok : Check.run p env i (xs ++ ys) = .ok env') :
    ∃ mid, Check.run p env i xs = .ok mid ∧ Check.run p mid (i + xs.length) ys = .ok env' := by
  induction xs generalizing env i with
  | nil => exact ⟨env, rfl, ok⟩
  | cons cmd xs ih =>
    rw [List.cons_append, Check.run] at ok
    split at ok <;> try contradiction
    next u first =>
      obtain ⟨mid, left, right⟩ := ih ok
      exact ⟨mid, by simp [Check.run, first, left], by simpa [Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm] using right⟩

theorem checked_prefix {prog : CheckedProgram} {pre post : List Op}
    (eq : prog.program.ops.toList = pre ++ post) :
    ∃ env, Check.run prog.program {} 0 pre = .ok env ∧ Sound env (pre.foldl update empty) := by
  obtain ⟨_, all, _⟩ := validate_run prog.verified
  rw [eq] at all
  obtain ⟨env, head, _⟩ := cut all
  exact ⟨env, head, initial.run head⟩

theorem checked_at {prog : CheckedProgram} {pre post : List Op} {o : Op}
    (eq : prog.program.ops.toList = pre ++ o :: post) :
    ∃ env env', Check.run prog.program {} 0 pre = .ok env ∧
      Check.step prog.program env o = .ok env' ∧
      Sound env (pre.foldl update empty) ∧ Granted env o := by
  obtain ⟨_, all, _⟩ := validate_run prog.verified
  rw [eq] at all
  obtain ⟨env, head, rest⟩ := cut all
  rw [Check.run] at rest
  split at rest <;> try contradiction
  next after one => exact ⟨env, after, head, one, initial.run head, ((initial.run head).step one).2⟩

end LLVOS.Ownership.Numeric
