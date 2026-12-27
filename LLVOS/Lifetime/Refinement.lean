module

public import LLVOS.Lifetime.VerifyTrace

public section

namespace LLVOS.Lifetime

variable {p : CheckedProgram} {n : Nat} {domains : Array Nat}
  {actual : Fin n → Trace} {result : Outcome} {t : Trace} {prep : Preparation}

theorem Safe.closed (h : Safe p result t) : World.trace .cold (observed t) = some .closed :=
  Lifetime.closed h.lifecycle

theorem Safe.once (h : Safe p result t) :
    (observed t).count .init = 1 ∧ (observed t).count .drain = 1 ∧
    (observed t).count .finalize = 1 ∧ (observed t).count .close = 1 :=
  World.once h.closed

theorem Safe.balanced (h : Safe p result t) (key : Key) :
    ((changes t).filterMap takeKey).count key = ((changes t).filterMap giveKey).count key :=
  Lifetime.balanced h.clean key

/-- Each observed reference count after borrowing or returning a field
    agrees with the corresponding transition in the checker. -/
theorem Safe.access (h : Safe p result t) {id : Nat} (pub : id ∈ published t)
    {pre post : List Sample} {x : Sample} (cut : samples t id = pre ++ x :: post) :
    ∃ s a, accessTrace .owned pre = some s ∧ s.step x.action = some a ∧
      readerCount a = x.readers ∧ accessTrace a post = some .released :=
  access_at (cut ▸ h.fields id pub)

/-- In the raw stream a drop requires exclusive ownership, and the field
    is never borrowed or dropped a second time. -/
theorem Safe.drop (h : Safe p result t) {id : Nat} (pub : id ∈ published t)
    {pre post : List Record} {step reason : Nat}
    (cut : t.toList = pre ++ ⟨"drop", step, id, #[reason]⟩ :: post) :
    accessTrace .owned (pre.filterMap (sample id)) = some .owned ∧
      post.filterMap (sample id) = [] := by
  have ok := h.fields id pub
  rw [samples, cut, List.filterMap_append, List.filterMap_cons] at ok
  have hit : sample id ⟨"drop", step, id, #[reason]⟩ = some ⟨.release, 0⟩ := by
    simp [sample, guard]
  rw [hit] at ok
  exact at_drop ok

theorem Safe.prefix (h : Safe p result t) {pre post : List Change}
    (cut : changes t = pre ++ post) :
    ∃ s, replay [] pre = some s ∧ Sound s ∧ replay s post = some [] :=
  prefix_sound (cut ▸ h.clean)

/-- The abstract World and physical resource ledger both admit the same
    cut of the actual rank stream, including cuts inside a wait or epoch. -/
theorem Safe.cut (h : Safe p result t) {pre post : List Record}
    (cut : t.toList = pre ++ post) :
    ∃ w s, World.trace .cold (pre.filterMap abstractEvent) = some w ∧
      World.trace w (post.filterMap abstractEvent) = some .closed ∧
      replay [] (pre.flatMap (changesOf t)) = some s ∧ Sound s ∧
      replay s (post.flatMap (changesOf t)) = some [] := by
  have world := h.closed
  rw [observed, cut, List.filterMap_append, World.trace_append] at world
  obtain ⟨s, ledger⟩ := h.prefix (by rw [changes, cut, List.flatMap_append])
  cases hw : World.trace .cold (pre.filterMap abstractEvent) with
  | none => simp [hw] at world
  | some w => exact ⟨w, s, rfl, by simpa [hw] using world, ledger⟩

theorem Safe.release (h : Safe p result t) {pre post : List Change} {k : Key}
    (cut : changes t = pre ++ .give k :: post) :
    ∃ s, replay [] pre = some s ∧ k ∈ keys s ∧ ∀ x ∈ s, k ∉ x.needs :=
  release_safe (cut ▸ h.clean)

/-- Issuing a request requires a fresh slot and live buffers for this
    destination and stride, even when other stages use the same slot. -/
theorem Safe.fpPost (h : Safe p result t) {pre post : List Record}
    {step dest stride slot send peer : Nat}
    (cut : t.toList = pre ++ ⟨"fp-request", step, dest, #[stride, slot, send, peer]⟩ :: post) :
    ∃ s, replay [] (pre.flatMap (changesOf t)) = some s ∧
      .fpRequest dest stride slot ∉ keys s ∧ .fpBuffers dest stride ∈ keys s := by
  have ok := h.clean
  rw [changes, cut, List.flatMap_append, List.flatMap_cons] at ok
  change replay [] (pre.flatMap (changesOf t) ++
    .take (.fpRequest dest stride slot) [.fpBuffers dest stride] ::
    post.flatMap (changesOf t)) = some [] at ok
  obtain ⟨s, _, run, _, issued, _⟩ := at_change ok
  simp only [advance, canTake_iff] at issued
  split at issued
  · rename_i use
    exact ⟨s, run, use.1, use.2 _ (by simp)⟩
  · contradiction

/-- At the end of a butterfly stage its buffers still exist and no live
    lease, including a request from any slot, depends on them. -/
theorem Safe.fpEnd (h : Safe p result t) {pre post : List Record} {step dest stride : Nat}
    (cut : t.toList = pre ++ ⟨"fp-end", step, dest, #[stride]⟩ :: post) :
    ∃ s, replay [] (pre.flatMap (changesOf t)) = some s ∧
      .fpBuffers dest stride ∈ keys s ∧ ∀ x ∈ s, .fpBuffers dest stride ∉ x.needs := by
  apply h.release (post := post.flatMap (changesOf t))
  rw [changes, cut, List.flatMap_append, List.flatMap_cons]
  rfl

/-- The pending count at every record boundary is exactly the number of
    distinct unresolved logical tickets. These include windows until their
    own close and exchanges until their wait returns, regardless of polling. -/
theorem Safe.pending (h : Safe p result t) {pre post : List Record}
    (cut : t.toList = pre ++ post) :
    ∃ w ids, World.trace .cold (pre.filterMap abstractEvent) = some w ∧
      tickets [] pre = some ids ∧ ids.Nodup ∧ w.pending = ids.length ∧
      tickets ids post = some [] := by
  obtain ⟨w, _, state, _⟩ := h.cut cut
  have ht := h.discharged
  rw [cut, tickets_append] at ht
  cases hp : tickets [] pre with
  | none => simp [hp] at ht
  | some ids =>
    have proof := tickets_count (ids := []) (by simp) rfl state hp
    exact ⟨w, ids, state, rfl, proof.1, proof.2, by simpa [hp] using ht⟩

theorem Safe.drain (h : Safe p result t) {pre post : List Change}
    (cut : changes t = pre ++ .drain :: post) :
    ∃ s, replay [] pre = some s ∧ ∀ k ∈ keys s, canDrain k = true :=
  at_drain (cut ▸ h.clean)

private theorem suffix_changes (t : Trace) (jit : Bool) :
    (suffix jit).flatMap (changesOf t) = .finalize jit :: (if jit then [.give .jit] else []) := by
  cases jit <;> rfl

private theorem suffix_events (jit : Bool) :
    (suffix jit).filterMap abstractEvent = [.finalize, .close] := by
  cases jit <;> rfl

/-- At the actual call boundary the abstract World is quiescent. The
    physical inventory is empty except for any ORC engine, which remains
    live through the observed return. Both records carry the owner check. -/
theorem Verified.finalization (h : Verified p result t prep) :
    World.trace .cold ((before t).filterMap abstractEvent) = some (.draining 0) ∧
    replay [] ((before t).flatMap (changesOf t)) = some (retained prep.engine) ∧
    t.toList = before t ++ suffix prep.engine := by
  have w := h.closed
  rw [observed, h.stop, List.filterMap_append, suffix_events] at w
  have physical := h.clean
  rw [changes, h.stop, List.flatMap_append, suffix_changes] at physical
  exact ⟨(World.before_finalize w).1, at_finalize physical, h.stop⟩

variable {version : Nat}

theorem CheckedTrace.agreement (run : CheckedTrace p result domains actual version) (a b : Fin n) :
    observed (actual a) = observed (actual b) :=
  (run.safe a).lifecycle.trans (run.safe b).lifecycle.symm

theorem CheckedTrace.accepted (run : CheckedTrace p .success domains actual version) (r : Fin n) :
    votes (actual r) = [(1, 1)] ∧ (run.prep r).engine = true := by
  have all : unanimous run.prep = true := run.decision
  have yes := List.all_eq_true.mp all r (List.mem_finRange r)
  exact ⟨by rw [(run.safe r).vote, yes]; rfl, (run.safe r).engine yes⟩

theorem CheckedTrace.projection (run : CheckedTrace p .success domains actual version) (r : Fin n) :
    let compiled : Bound p n domains version := run.program
    observed (actual r) = .init ::
      (((compiled.plan.project r).steps.map Protocol.Step.erase).filterMap Op.event? ++
       [.drain, .finalize, .close]) :=
  projected (Bound.bound run.program) (run.safe r).lifecycle r

/-- Every successfully prepared rank retains exactly its JIT at
    finalization. In particular no MPI request, communicator, window,
    CPU task, field or worker pool is live there. -/
theorem CheckedTrace.quiescent (run : CheckedTrace p .success domains actual version) (r : Fin n) :
    let t := actual r
    World.trace .cold ((before t).filterMap abstractEvent) = some (.draining 0) ∧
    replay [] ((before t).flatMap (changesOf t)) = some [⟨.jit, []⟩] ∧
    t.toList = before t ++ suffix true := by
  have h := (run.safe r).finalization
  rw [(run.accepted r).2] at h
  exact h

/-- Rejection needs a real veto. Every rank reports the global no vote,
    runs no abstract user operations, and still closes its World. -/
theorem CheckedTrace.rejection (run : CheckedTrace p .rejected domains actual version) :
    (∃ r, votes (actual r) = [(0, 0)]) ∧
    ∀ r, votes (actual r) = [((run.prep r).ready.toNat, 0)] ∧
      observed (actual r) = [.init, .drain, .finalize, .close] ∧
      World.trace .cold (observed (actual r)) = some .closed := by
  have no : unanimous run.prep = false := run.decision
  obtain ⟨r, _, veto⟩ := List.all_eq_false.mp no
  exact ⟨⟨r, by rw [(run.safe r).vote, Bool.eq_false_iff.mpr veto]; rfl⟩, fun x =>
    ⟨(run.safe x).vote, (run.safe x).lifecycle, (run.safe x).closed⟩⟩


/-- The current CPU fragment drains after the last logical obligation.
    Only automatic field, worker, communicator and JIT cleanup can remain. -/
theorem Safe.atDrain (h : Safe p result t) {pre post : List Record} {fields : Nat}
    (cut : t.toList = pre ++ ⟨"drain", 0, 0, #[0, 0, 0, 0, fields]⟩ :: post) :
    World.trace .cold (pre.filterMap abstractEvent) = some (.active 0) ∧
    tickets [] pre = some [] ∧
    ∃ s, replay [] (pre.flatMap (changesOf t)) = some s ∧ ∀ k ∈ keys s, canDrain k = true := by
  obtain ⟨w, ids, run, names, _, count, rest⟩ := h.pending cut
  cases ids with
  | cons => contradiction
  | nil =>
    have world := h.closed
    rw [observed, cut, List.filterMap_append, World.trace_append, run, Option.bind_some] at world
    change World.trace w (.drain :: post.filterMap abstractEvent) = some .closed at world
    have active : w = .active 0 := by
      cases w with
      | active k => exact congrArg _ count
      | draining k => cases k <;> contradiction
      | _ => contradiction
    refine ⟨active ▸ run, names, h.drain (post := post.flatMap (changesOf t)) ?_⟩
    rw [changes, cut, List.flatMap_append, List.flatMap_cons]
    rfl

end LLVOS.Lifetime
