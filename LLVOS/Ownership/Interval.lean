module

public import LLVOS.Ownership.Prefix

@[expose] public section

/-! Temporal consequences for any contiguous block of source instructions. -/

namespace LLVOS.Ownership
open Verify

variable {s t : State} {source : Parser.Source} {lines : List Parser.Line}
    {k : String} {r id : Nat} {v : Slice} {w : Window}

/-- A property stable under the emitted instructions is stable across the
    source block, including any number of erased splits and merges. -/
theorem across (ok : run source s lines = .ok t) {P : Context → Prop}
    {tail : List Op} (code : t.code.toList = s.code.toList ++ tail)
    (start : P s.context)
    (keep : ∀ {c d op}, Preserves c d op → (∀ o ∈ op.toList, o ∈ tail) → P c → P d) :
    P t.context := by
  induction lines generalizing s tail with
  | nil => cases ok; exact start
  | cons line rest ih =>
    rw [run] at ok
    obtain ⟨u, first, restOk⟩ := bind_ok.mp ok
    obtain ⟨op, _, out, h⟩ := step_effect first
    obtain ⟨xs, after⟩ := run_code restOk
    have eq : tail = op.toList ++ xs := by
      apply List.append_cancel_left (as := s.code.toList)
      rw [← code, after, out, record_code, List.append_assoc]
    subst tail
    exact ih restOk after (keep h (fun _ hin => List.mem_append_left _ hin) start)
      (fun change included => keep change (fun o hin => List.mem_append_right _ (included o hin)))

theorem consumed_forever (ok : run source s lines = .ok t)
    (old : s.context.env.lookup k = some .consumed) :
    t.context.env.lookup k = some .consumed := by
  obtain ⟨_, code⟩ := run_code ok
  refine across ok (P := fun c => c.env.lookup k = some .consumed) code old ?_
  intro c d op h _ found
  rcases h.retained found trivial with unchanged | ⟨_, _, retired⟩
  · exact unchanged
  · cases retired

theorem returned_forever (ok : run source s lines = .ok t)
    (old : s.context.env.lookup k = some (.returned id w)) :
    t.context.env.lookup k = some (.returned id w) ∨ t.context.env.lookup k = some .consumed := by
  obtain ⟨_, code⟩ := run_code ok
  refine across ok (P := fun c => c.env.lookup k = some (.returned id w) ∨
      c.env.lookup k = some .consumed) code (.inl old) ?_
  intro c d op h _ found
  rcases found with before | before
  · rcases h.retained before trivial with same | ⟨_, after, ended⟩
    · exact .inl same
    · cases ended; exact .inr after
  · rcases h.retained before trivial with same | ⟨_, _, ended⟩
    · exact .inr same
    · cases ended

theorem task_until_wait {dst : Access} (ok : run source s lines = .ok t)
    {tail : List Op} (code : t.code.toList = s.code.toList ++ tail)
    (old : s.context.env.lookup k = some (.pending id (.task v) dst))
    (noWait : Op.memory (.awaitTask id) ∉ tail) :
    t.context.env.lookup k = some (.pending id (.task v) dst) := by
  refine across ok (P := fun c => c.env.lookup k = some (.pending id (.task v) dst)) code old ?_
  intro c d op h inside found
  rcases h.retained found trivial with same | ⟨_, _, ending⟩
  · exact same
  · cases ending
    exact (noWait (inside _ (by simp))).elim

/-- A worker keeps its input even if an unrelated task reading the same
    region has already been joined. Only the matching wait can consume the
    write ticket, which is a prerequisite for returning the read ticket. -/
theorem stencil_read_until_wait {ticket : Nat} {job : String} {dst : Slice}
    (ok : run source s lines = .ok t)
    {tail : List Op} (code : t.code.toList = s.code.toList ++ tail)
    (input : s.context.env.lookup k = some (.inputRead id v job))
    (output : s.context.env.lookup job = some (.pending ticket (.task dst) .writer))
    (noWait : Op.memory (.awaitTask ticket) ∉ tail) :
    t.context.env.lookup k = some (.inputRead id v job) ∧
    t.context.env.lookup job = some (.pending ticket (.task dst) .writer) := by
  refine across ok (P := fun c => c.env.lookup k = some (.inputRead id v job) ∧
    c.env.lookup job = some (.pending ticket (.task dst) .writer)) code ⟨input, output⟩ ?_
  intro c d op h inside found
  constructor
  · rcases h.retained found.1 trivial with same | ⟨_, _, ending⟩
    · exact same
    · cases ending with
      | finishRead waited => simp [found.2] at waited
  · rcases h.retained found.2 trivial with same | ⟨_, _, ending⟩
    · exact same
    · cases ending
      exact (noWait (inside _ (by simp))).elim

/-- The neighbor read immediately precedes the write ticket. -/
theorem stencil_until_wait {job : String} {dst : Slice} (ok : run source s lines = .ok t)
    {tail : List Op} (code : t.code.toList = s.code.toList ++ tail)
    (input : s.context.env.lookup k = some (.inputRead id v job))
    (output : s.context.env.lookup job = some (.pending (id+1) (.task dst) .writer))
    (noWait : Op.memory (.awaitTask (id+1)) ∉ tail) :
    t.context.env.lookup k = some (.inputRead id v job) ∧
    t.context.env.lookup job = some (.pending (id+1) (.task dst) .writer) :=
  stencil_read_until_wait ok code input output noWait

theorem window_until_close (ok : run source s lines = .ok t)
    {tail : List Op} (code : t.code.toList = s.code.toList ++ tail)
    (old : s.context.env.lookup k = some (.window id w))
    (noClose : ∀ commit, Op.memory (.close id commit) ∉ tail) :
    t.context.env.lookup k = some (.window id w) := by
  refine across ok (P := fun c => c.env.lookup k = some (.window id w)) code old ?_
  intro c d op h inside found
  rcases h.retained found trivial with same | ⟨_, _, ending⟩
  · exact same
  · cases ending
    · exact (noClose true (inside _ (by simp))).elim
    · exact (noClose false (inside _ (by simp))).elim
    · exact (noClose true (inside _ (by simp))).elim

/-- Keep the previous contributions reserved as long as *one* other
    handle in the same group stays open. Closing unrelated groups is allowed. -/
theorem returned_until_last {other : String} {handle group : Nat} {active : Window}
    (ok : run source s lines = .ok t)
    {tail : List Op} (code : t.code.toList = s.code.toList ++ tail)
    (old : s.context.env.lookup k = some (.returned id w))
    (add : w.right.group? = some group)
    (still : s.context.env.lookup other = some (.window handle active))
    (same : active.right.group? = some group)
    (noClose : ∀ commit, Op.memory (.close handle commit) ∉ tail) :
    t.context.env.lookup k = some (.returned id w) := by
  suffices t.context.env.lookup k = some (.returned id w) ∧
      t.context.env.lookup other = some (.window handle active) from this.1
  refine across ok (P := fun c => c.env.lookup k = some (.returned id w) ∧
    c.env.lookup other = some (.window handle active)) code ⟨old, still⟩ ?_
  rintro c d op h inside ⟨prior, opened⟩
  constructor
  · rcases h.retained prior trivial with held | ⟨_, _, done_⟩
    · exact held
    · cases done_ with
      | @commit _ _ g key j win member closing _ last =>
        have eq := Option.some.inj (member.symm.trans add)
        subst g
        by_cases ne : other = key
        · subst key
          have ref := Binding.window.inj (Option.some.inj (closing.symm.trans opened))
          exact (noClose true (ref.1 ▸ inside (.memory (.close j true)) (by simp))).elim
        · exact (last ne opened same).elim
  · rcases h.retained opened trivial with held | ⟨_, _, done_⟩
    · exact held
    · cases done_
      · exact (noClose true (inside _ (by simp))).elim
      · exact (noClose false (inside _ (by simp))).elim
      · exact (noClose true (inside _ (by simp))).elim

def allocId : Op → Option Nat
  | .memory (.alloc x) => some x.region
  | _ => none

theorem allocation_order (ok : run source s lines = .ok t) :
    ∃ tail, t.code.toList = s.code.toList ++ tail ∧
      (∀ id ∈ tail.filterMap allocId, s.context.next ≤ id) ∧
      (tail.filterMap allocId).Pairwise (· < ·) := by
  induction lines generalizing s with
  | nil => cases ok; exact ⟨[], by simp⟩
  | cons line ls ih =>
    rw [run] at ok
    obtain ⟨u, fst, after⟩ := bind_ok.mp ok
    obtain ⟨op, _, out, h⟩ := step_effect fst
    obtain ⟨xs, eq, bound, ordered⟩ := ih after
    refine ⟨op.toList ++ xs, by rw [eq, out, record_code, List.append_assoc], ?_⟩
    rw [List.filterMap_append]
    have none (e : op.toList.filterMap allocId = []) :
        (∀ j ∈ (op.toList.filterMap allocId ++ xs.filterMap allocId), s.context.next ≤ j) ∧
          (op.toList.filterMap allocId ++ xs.filterMap allocId).Pairwise (· < ·) := by
      rw [e, List.nil_append]
      exact ⟨fun j hj => Nat.le_trans h.next (bound j hj), ordered⟩
    cases op with
    | none => exact none rfl
    | some cmd =>
      cases cmd <;> try exact none rfl
      next action =>
        cases action <;> try exact none rfl
        next v =>
          obtain ⟨issued, advanced, _⟩ := h.issued
          have later (j) (hj : j ∈ xs.filterMap allocId) : v.region < j := by
            rw [issued]
            exact Nat.le_trans (Nat.le_of_eq advanced.symm) (bound j hj)
          change (∀ j ∈ v.region :: xs.filterMap allocId, s.context.next ≤ j) ∧
              (v.region :: xs.filterMap allocId).Pairwise (· < ·)
          refine ⟨?_, List.pairwise_cons.mpr ⟨later, ordered⟩⟩
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact Nat.le_of_eq issued.symm
          · exact Nat.le_trans h.next (bound j hj)

/-- Numeric allocation IDs act as generations for this straight-line IR.
    Even freeing a region never permits reissuing its identity. -/
theorem allocation_ids {prog} (ok : verify source = .ok prog) :
    (prog.program.ops.toList.filterMap allocId).Pairwise (· < ·) := by
  obtain ⟨_, ran, _, same⟩ := verify_run ok
  obtain ⟨tail, code, _, strict⟩ := allocation_order ran
  simpa [same, code, initial] using strict

theorem released_forever (ok : run source s lines = .ok t)
    (issued : r < s.context.next) (released : heap s r = none) :
    heap t r = none := by
  obtain ⟨tail, code, bound, strict⟩ := allocation_order ok
  unfold heap
  rw [code, List.foldl_append]
  suffices ∀ m : Heap, m r = none → tail.foldl update m r = none from this _ released
  clear code ok strict
  induction tail with
  | nil => exact fun _ e => e
  | cons cmd cmds ih =>
    intro m absent
    apply ih
    · intro j hj
      apply bound j
      simp only [List.filterMap_cons]
      cases allocId cmd <;> simp [hj]
    · cases cmd <;> try exact absent
      next op =>
        cases op <;> try exact absent
        case alloc v =>
          have ne : r ≠ v.region := by
            intro eq
            exact (Nat.not_le_of_lt issued) (bound r (by simp [allocId, eq]))
          simp [update, ne, absent]
        case free i => simp [update, absent]

theorem Safe.inaccessible {c m} (h : Safe c m) (gone : m r = none) :
    (∀ {name v}, Owner c name v → v.region ≠ r) ∧
    (∀ {name l}, Held c name l → l.view.region ≠ r) := by
  constructor
  · rintro name v own rfl
    rw [(h.bounds own).1] at gone
    contradiction
  · rintro name l held rfl
    rw [(h.loan_bounds held).1] at gone
    contradiction

/-- Relate the word-oriented language to byte ranges used by storage
    projection. No alignment assumption on the queried byte is needed. -/
def CoversByte (v : Slice) (r byte : Nat) : Prop :=
  v.region = r ∧ v.bytes.start ≤ byte ∧ byte < v.bytes.stop

theorem covers_byte_iff {byte : Nat} :
    CoversByte v r byte ↔ Hits v r (byte / 8) := by
  simp only [CoversByte, Hits, Slice.bytes, Memory.Range.stop, Slice.stop]
  omega

def OwnsByte (c : Context) (name : String) (region byte : Nat) : Prop :=
  ∃ x, Owner c name x ∧ CoversByte x region byte

theorem Safe.byte_owner {c m d byte} (h : Safe c m) (live : m r = some d)
    (bound : byte < 8 * d.1) :
    ∃ name, OwnsByte c name r byte ∧ ∀ other, OwnsByte c other r byte → other = name := by
  simp only [OwnsByte, covers_byte_iff]
  exact h.exactly_one live (show byte / 8 < d.1 by omega)

theorem Safe.byte_overlap {c m a b x y byte} (h : Safe c m)
    (hx : Held c a x) (hy : Held c b y) (diff : a ≠ b)
    (first : CoversByte x.view r byte) (second : CoversByte y.view r byte) :
    (x.right = .read ∧ y.right = .read) ∨
      ∃ g, x.right = .accumulate g ∧ y.right = .accumulate g :=
  h.overlap hx hy diff (covers_byte_iff.mp first) (covers_byte_iff.mp second)

end LLVOS.Ownership
