module

public import LLVOS.Control.Reference
public import LLVOS.Ownership

public section

namespace LLVOS.Control
open Ownership Ownership.Tickets Ownership.Numeric

def Entry.tickets (s : Entry) := s.slots.filterMap (fun x => ofSlot x.2)

private theorem noTickets {l : Live} (h : l.all (fun p => ownedField p.2)) :
    l.filterMap (fun x => ofSlot x.2) = [] := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨field, rest⟩ := h
    have empty : ofSlot p.2 = none := by
      cases e : p.2 <;> simp [e, ownedField, ofSlot] at field ⊢
    simp [empty, ih rest]

theorem Edge.rekey_ticket (e : Edge) (p : Nat × Check.Slot) :
    ofSlot (e.rekey p).2 = ofSlot p.2 := by
  rcases p with ⟨i, s⟩
  cases s <;> rfl

/-- Transfers are simultaneous. There is no intermediate state at which
    a destination hides another input. Even equal read loans retain their
    multiplicity and open/returned status. -/
theorem Edge.conservation {e : Edge} {types : Array ScalarType} {s t : Entry}
    (h : e.transfer types s = .ok t) :
    e.used.Nodup ∧ (t.slots.map Prod.fst).Nodup ∧
    t.world = s.world ∧ t.tickets.Perm s.tickets := by
  unfold transfer at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i used
  split at h <;> try contradiction
  rename_i fields
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  split at h <;> try contradiction
  rename_i dst
  cases h
  have order := List.mergeSort_perm (e.moved s.slots) (fun a b => decide (a.1 ≤ b.1))
  refine ⟨used, (order.symm.map Prod.fst).nodup dst, rfl, ?_⟩
  have perm := (List.filter_append_perm (fun p => e.drops.contains p.1) s.slots).filterMap
    (fun x => ofSlot x.2)
  unfold discarded at fields
  rw [List.filterMap_append, noTickets fields, List.nil_append] at perm
  apply (order.filterMap (fun x => ofSlot x.2)).trans
  simpa only [moved, List.filterMap_map, Function.comp_def, rekey_ticket, Entry.tickets] using perm

/-- The loop entry contract does not depend on an iteration bound. -/
theorem Edge.join {left right : Edge} {types : Array ScalarType} {a b header : Entry}
    (first : left.transfer types a = .ok header) (back : right.transfer types b = .ok header) :
    a.world = b.world ∧ a.tickets.Perm b.tickets := by
  obtain ⟨_, _, hw, ht⟩ := Edge.conservation first
  obtain ⟨_, _, gw, gt⟩ := Edge.conservation back
  exact ⟨hw.symm.trans gw, ht.symm.trans gt⟩

abbrev Checked.Ran (p : Checked) (i : Nat) (out : Entry) : Prop :=
  ∃ start next count, p.analysis.entries[i]? = some start ∧
    checkBlock p.code p.program p.analysis.cfg p.analysis.defs p.analysis.types
      i next start = .ok (out, count)

/-- This statement quantifies over the branches of the admitted image,
    including branches that reference execution never selects. -/
theorem Checked.transfer (p : Checked) {i b} (src : p.code.blocks[i]? = some b)
    {e : Edge} (edge : e ∈ b.edges) :
    ∃ out dest, p.Ran i out ∧ p.analysis.entries[e.dest]? = some dest ∧
      e.transfer p.analysis.types out = .ok dest ∧ e.used.Nodup ∧
      (dest.slots.map Prod.fst).Nodup ∧ dest.world = out.world ∧ dest.tickets.Perm out.tickets := by
  obtain ⟨start, next, out, count, entry, ok, _, edges⟩ := p.analysis.covered i b src
  obtain ⟨dest, atDest, move⟩ := edges e edge
  exact ⟨out, dest, ⟨start, next, count, entry, ok⟩, atDest, move, Edge.conservation move⟩

theorem Checked.same_header (p : Checked) {i j a b} (first : p.code.blocks[i]? = some a)
    (back : p.code.blocks[j]? = some b) {e f : Edge} (left : e ∈ a.edges)
    (right : f ∈ b.edges) (same : e.dest = f.dest) :
    ∃ x y, p.Ran i x ∧ p.Ran j y ∧ x.world = y.world ∧ x.tickets.Perm y.tickets := by
  obtain ⟨x, u, hx, hu, ex, _⟩ := p.transfer first left
  obtain ⟨y, v, hy, hv, ey, _⟩ := p.transfer back right
  rw [same, hv] at hu
  cases Option.some.inj hu
  exact ⟨x, y, hx, hy, Edge.join ex ey⟩

theorem Checked.exit (p : Checked) {i b} (src : p.code.blocks[i]? = some b)
    (last : b.edges.isEmpty) : ∃ out, p.Ran i out ∧ out.closed := by
  obtain ⟨start, next, out, count, entry, ok, ret, _⟩ := p.analysis.covered i b src
  exact ⟨out, ⟨start, next, count, entry, ok⟩, ret last⟩

/-- A dynamic path uses fresh sites even when it visits the same basic
    block many times. Heap regions are a partial function of those sites.
    Every borrowed word belongs to a live region, write access is exclusive,
    and every loan is represented by one ticket at exactly that site. -/
structure Linear (env : Check.Env) (m : Heap) : Prop where
  allocated : regions env = m
  valid : ∀ {i l}, HeldAt env i l → Bounded m l.view
  exclusive : ∀ {i j r k a b}, HeldAt env i a → HeldAt env j b → a.right = .write →
    Hits a.view r k → Hits b.view r k → i = j
  backed : ∀ i l, HeldAt env i l ↔ ∃ q, sites env i = some q ∧ q.loan = l

theorem linear_of_sound {env m} (ok : Sound env m) : Linear env m := by
  refine ⟨ok.regions_eq, ok.valid, ?_, fun _ _ => held_iff⟩
  intro i j r k a b first second write x y
  by_cases eq : i = j
  · exact eq
  · have overlap := a.overlap_compatible b (ok.compatible first second eq)
      (x.1.trans y.1.symm) (Nat.lt_of_le_of_lt x.2.1 y.2.2) (Nat.lt_of_le_of_lt y.2.1 x.2.2)
    simp [write] at overlap

/-- No termination premise. This applies to every finite sequence of
    checked operations, including prefixes of non-terminating loops. -/
theorem linear_prefix {p : Program} {ops : List Op} {env : Check.Env}
    (h : Check.run p {} 0 ops = .ok env) : Linear env (ops.foldl update empty) :=
  linear_of_sound (Numeric.initial.run h)

theorem Reference.Run.linear (run : Reference.Run) {pre post : List Op}
    (cut : run.path.program.ops.toList = pre ++ post) :
    ∃ env, Check.run run.path.program {} 0 pre = .ok env ∧ Linear env (pre.foldl update empty) := by
  obtain ⟨env, ran, ok⟩ := checked_prefix cut
  exact ⟨env, ran, linear_of_sound ok⟩

theorem Reference.Run.returned (run : Reference.Run) :
    ∃ env, Check.run run.path.program {} 0 run.path.program.ops.toList = .ok env ∧
      regions env = empty ∧ ∀ i l, ¬HeldAt env i l :=
  checked_end run.path

end LLVOS.Control
