module

public import LLVOS.Ownership.Erasure
public import LLVOS.Ownership.Placement
public import LLVOS.Ownership.Retire
public import LLVOS.Protocol

@[expose] public section

/-! # Ownership preservation for LLO 1

    `compile_ownership` starts at the public compiler and covers every cut of
    the boot sequence. `verify_step` relates two adjacent cuts. An arbitrary
    numeric image has the independent `Numeric.checked_prefix` guarantee.
    The named partition is a property of the accepted source. -/

namespace LLVOS.Ownership
open Verify

variable {src : Parser.Source} {prog : CheckedProgram} {pre : List Parser.Line}
  {s : State} {env : Check.Env} {text : String}

theorem Numeric.Sound.overlap {m i j x y r k} (h : Sound env m)
    (left : HeldAt env i x) (right : HeldAt env j y) (different : i ≠ j)
    (hx : Hits x.view r k) (hy : Hits y.view r k) :
    (x.right = .read ∧ y.right = .read) ∨
      ∃ g, x.right = .accumulate g ∧ y.right = .accumulate g :=
  x.overlap_compatible y (h.compatible left right different)
    (hx.1.trans hy.1.symm) (Nat.lt_of_le_of_lt hx.2.1 hy.2.2)
    (Nat.lt_of_le_of_lt hy.2.1 hx.2.2)

theorem Numeric.Sound.exclusive {m i j x y r k} (h : Sound env m)
    (left : HeldAt env i x) (right : HeldAt env j y) (write : x.right = .write)
    (hx : Hits x.view r k) (hy : Hits y.view r k) : i = j := by
  by_cases e : i = j
  · exact e
  · have := h.overlap left right e hx hy
    simp [write] at this

theorem Numeric.Sound.cell_overlap {S : FinSystem} {n} {φ : FinSystem.Hom S (.flat n)}
    {m i j x y r addr} (h : Sound env m)
    (left : HeldAt env i x) (right : HeldAt env j y) (different : i ≠ j)
    (hx : CoversCell φ x.view r addr) (hy : CoversCell φ y.view r addr) :
    (x.right = .read ∧ y.right = .read) ∨
      ∃ g, x.right = .accumulate g ∧ y.right = .accumulate g := by
  obtain ⟨_, u, v⟩ := (h.valid left).common_word (h.valid right) hx hy
  exact h.overlap left right different u v

/-- The extent comes from the numeric allocation table. The unique owner
    is a source name. The ticket bijection also preserves pending returns. -/
structure Preserved (src : Parser.Source) (prog : CheckedProgram) (pre : List Parser.Line)
    (s : State) (env : Check.Env) : Prop where
  source : Cut src prog pre s
  numeric : Aligned prog s env
  tickets : Tickets.Match (Tickets.names s.context) (Tickets.sites env)
  exactly_one : ∀ {r d i}, Numeric.regions env r = some d → i < d.1 →
    ∃ name, Owns s.context name r i ∧ ∀ other, Owns s.context other r i → other = name
  backed : ∀ {id l}, Numeric.HeldAt env id l →
    ∃ name v, Owner s.context name v ∧ Within l.view v
  overlap : ∀ {a b x y r i}, Held s.context a x → Held s.context b y → a ≠ b →
    Hits x.view r i → Hits y.view r i →
    (x.right = .read ∧ y.right = .read) ∨
      ∃ g, x.right = .accumulate g ∧ y.right = .accumulate g
  exclusive : ∀ {a b x y r i}, Held s.context a x → Held s.context b y → x.right = .write →
    Hits x.view r i → Hits y.view r i → a = b
  reserve : ∀ v mode, Check.reserve env v mode = .ok () ↔
    Bounded (heap s) v ∧ s.context.available ⟨v, mode⟩ = .ok ()

theorem Cut.preserved (h : Cut src prog pre s) : ∃ env, Preserved src prog pre s env := by
  obtain ⟨env, a⟩ := h.align
  refine ⟨env, h, a, a.tickets h.reached, ?_, a.backed h,
    h.safe.overlap, h.safe.exclusive, a.reserve_iff h⟩
  intro r d i live bound
  rw [a.sound.regions_eq] at live
  exact h.safe.exactly_one live bound

/-- A numeric write necessarily uses an open source handle. Its entire
    destination belongs to one owner, and every overlapping loan is its own. -/
theorem Preserved.put_exclusive (p : Preserved src prog pre s env)
    {id value next} (ok : Check.step prog.program env (.memory (.put id value)) = .ok next) :
    ∃ handle owner v w, s.context.env.lookup handle = some (.window id w) ∧
      w.right = .write ∧ Owner s.context owner v ∧ Within w.view v ∧
      ∀ {other loan r i}, Held s.context other loan → Hits w.view r i →
        Hits loan.view r i → handle = other := by
  obtain ⟨w, opened, write⟩ := (p.numeric.sound.step ok).2
  obtain ⟨handle, found, loan⟩ := p.numeric.open_window p.source opened
  obtain ⟨owner, v, own, sub⟩ := p.source.safe.backed loan
  exact ⟨handle, owner, v, w, found, write, own, sub,
    fun held => p.exclusive loan held write⟩

/-- R2. Successful compilation suffices. No assumption about a particular
    split tree, number of allocations, borrow schedule, or world size. -/
theorem compile_ownership (ok : compile text = .ok prog) :
    ∃ src, Parser.parse text = .ok src ∧
      ∀ pre post, src.boot = pre ++ post → ∃ s env, Preserved src prog pre s env := by
  obtain ⟨source, parsed, cuts⟩ := compile_prefix ok
  refine ⟨source, parsed, fun pre post eq => ?_⟩
  obtain ⟨s, h⟩ := cuts pre post eq
  exact ⟨s, h.preserved⟩

theorem compile_ownership_at (ok : compile text = .ok prog)
    (parsed : Parser.parse text = .ok src) (n : Nat) :
    ∃ s env, Preserved src prog (src.boot.take n) s env := by
  obtain ⟨s, h⟩ := compiled_at ok parsed n
  exact ⟨s, h.preserved⟩

/-- Conversely, choose the cut on a projected rank first. Every such
    prefix is the image of a safe source prefix. Erased partitions can
    give multiple source prefixes with the same image. -/
theorem compile_rank_prefix (ok : compile text = .ok prog) {n : Nat}
    {plan : Protocol.Plan (Protocol.system n prog.program.layout) n}
    (bound : Protocol.bind prog n = .ok plan) (rank : Fin n)
    {first last : List Protocol.LocalStep} (cut : (plan.project rank).steps = first ++ last) :
    ∃ src pre post s env, Parser.parse text = .ok src ∧ src.boot = pre ++ post ∧
      s.code.toList = first.map Protocol.Step.erase ∧ Preserved src prog pre s env := by
  obtain ⟨src, parsed, verified⟩ := compile_verified ok
  have image := (Protocol.erase_project prog plan bound rank).symm
  rw [cut, List.map_append] at image
  obtain ⟨pre, post, s, lines, h, code⟩ := verify_numeric_prefix verified image
  obtain ⟨env, p⟩ := h.preserved
  exact ⟨src, pre, post, s, env, parsed, lines, code, p⟩

end LLVOS.Ownership
