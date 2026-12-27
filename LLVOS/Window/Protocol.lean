module

public import LLVOS.Protocol
public import LLVOS.Window.Layout

@[expose] public section

/-! The CPU window descriptor is a compact product of participating ranks
    and ordered fragments. Keep these two factors shared by specialization,
    protocol inspection and the owner-side accumulation semantics. -/

namespace LLVOS

open FinSystem Memory
variable {S : FinSystem} {n : Nat}

namespace Target

def selected (t : Target) (d : Protocol.Direct S n) (x : S.Node) : Bool :=
  t.includes (d.index x)

def localPids (t : Target) (d : Protocol.Direct S n) (r : Fin n) :=
  (d.placement.users (t.selected d) r).map d.index

def active (t : Target) (d : Protocol.Direct S n) : List (Fin n) :=
  d.placement.participants (t.selected d)

def pids (t : Target) (d : Protocol.Direct S n) :=
  ((S.nodes.list ()).map d.index).filter t.includes

theorem pid_partition (t : Target) (d : Protocol.Direct S n) :
    ((t.active d).flatMap (t.localPids d)).Perm (t.pids d) := by
  have h := (d.placement.users_partition (t.selected d)).map d.index
  rw [List.map_flatMap] at h
  unfold pids
  rw [List.filter_map]
  exact h

theorem mem_pids (t : Target) (d : Protocol.Direct S n) (x : S.Node) :
    d.index x ∈ t.pids d ↔ t.includes (d.index x) = true := by
  rw [pids, List.mem_filter, and_iff_right]
  exact List.mem_map.mpr ⟨x, S.nodes.complete x, rfl⟩

theorem pids_nodup (t : Target) (d : Protocol.Direct S n) : (t.pids d).Nodup := by
  apply List.Pairwise.filter
  apply List.pairwise_map.mpr
  exact S.nodes.nodup.imp fun ne he => ne (d.injective he)

theorem local_pid (t : Target) (d : Protocol.Direct S n) (r : Fin n) (x : S.Node) :
    d.index x ∈ t.localPids d r ↔ d.placement.node x = r ∧ t.includes (d.index x) := by
  rw [localPids, List.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩
    rw [d.injective he] at hy
    exact (d.placement.mem_users ..).mp hy
  · exact fun h => ⟨x, (d.placement.mem_users ..).mpr h, rfl⟩

end Target

namespace Window

structure Row (S : FinSystem) where
  shard : Shard S
  backend : Backend

/-- The owner, local offset and length survive transport choice. -/
def Row.words (row : Row S) : List Nat :=
  [row.shard.device, row.shard.bytes.start / 8, row.shard.bytes.length / 8]

def additiveRoute (ranks : List (Fin n)) (owner : Fin n) : Backend :=
  if ranks = [owner] then .localView else .messages

/-- Prefer messages for at most 512 bytes of ordinary remote storage.
    Replay of pre-v5 captures retains their RMA-first policy. -/
def shortMessageBytes : Nat := 512

/-- One row per borrowed fragment. A distributed add always sends partial
    sums to the owner. Reads and writes have a single logical user. -/
def capabilities (w : Window) (together : Bool) (support : WindowSupport)
    (bytes : Nat) (legacyRma := false) : Capabilities :=
  let preferMessages := !legacyRma && support.messages && bytes ≤ shortMessageBytes
  let rma := w.route == .rma || (w.route == .auto && !w.view.shared && !preferMessages)
  let shared := w.route == .shared || (w.route == .auto && w.view.shared)
  { localAccess := true
    sameHost := together
    mapping := shared && support.shared
    winCreate := rma && support.rma
    get := rma && support.rma
    put := rma && support.rma
    pointToPoint := support.messages && (w.route == .messages || w.route == .auto) }

def routeFor (d : Protocol.Direct S n) (w : Window) (ranks : List (Fin n))
    (user : S.Node) (domains : Array Nat) (s : Shard S) (legacyRma := false) :
    Except String Backend := do
  if w.right.group?.isSome then
    let route := additiveRoute ranks (d.placement.node s.owner)
    if route == .messages && (w.route == .localOnly || !d.windows.messages) then
      throw "remote contributor requires messages"
    return route
  let together := domains.isEmpty || domains[d.rank user]? == domains[s.device]?
  let _ : DecidableEq (flat n).Node := inferInstanceAs (DecidableEq (Fin n))
  let caps := w.capabilities together d.windows s.bytes.length legacyRma
  return (← select d.placement.toHom user s.owner w.right caps).backend

/-- Automatic short remote reads and writes take exactly the message path,
    independently of the shared-memory domains or RMA availability. -/
theorem routeFor_short (d : Protocol.Direct S n) (w : Window) (ranks : List (Fin n))
    (user : S.Node) (domains : Array Nat) (s : Shard S)
    (ordinary : w.right.group? = none) (storage : w.view.shared = false)
    (auto : w.route = .auto) (available : d.windows.messages = true)
    (remote : d.placement.node user ≠ d.placement.node s.owner)
    (short : s.bytes.length ≤ shortMessageBytes) :
    routeFor d w ranks user domains s = .ok .messages := by
  simp [routeFor, ordinary, select, capabilities, auto, storage, available, short, remote]
  rfl

/-- A forced RMA request bypasses the size threshold. -/
theorem routeFor_rma (d : Protocol.Direct S n) (w : Window) (ranks : List (Fin n))
    (user : S.Node) (domains : Array Nat) (s : Shard S)
    (ordinary : w.right.group? = none) (forced : w.route = .rma)
    (available : d.windows.rma = true)
    (remote : d.placement.node user ≠ d.placement.node s.owner) :
    routeFor d w ranks user domains s = .ok .mpiWindow := by
  simp [routeFor, ordinary, select, capabilities, forced, available, remote]
  rfl

structure Plan (d : Protocol.Direct S n) (w : Window) where
  user : S.Node
  chosen : w.user.selected d user = true
  ranks : List (Fin n)
  rows : List (Row S)
  membership : ranks = w.user.active d
  coverage : rows.map Row.shard = Storage.parts d.placement.toHom w.view
  mode : w.checkMode = .ok ()
  realized : ∃ domains legacyRma, ∀ row ∈ rows,
    routeFor d w ranks user domains row.shard legacyRma = .ok row.backend

variable {d : Protocol.Direct S n} {w : Window}

def Plan.borrower (plan : Plan d w) := d.index plan.user

theorem Plan.participates (plan : Plan d w) : d.placement.node plan.user ∈ plan.ranks := by
  rw [plan.membership]
  exact (d.placement.mem_participants ..).mpr ⟨plan.user, rfl, plan.chosen⟩

theorem Plan.allocated (plan : Plan d w) {i : Nat} (hi : i < w.view.total) :
    ∃ a, (Storage.cells (Storage.shards d.placement.toHom w.view.total))[i]? = some a := by
  have len := Storage.shards_length d.placement.toHom w.view.total
    (List.length_pos_of_mem (S.nodes.complete plan.user))
  have bound := len.symm ▸ hi
  exact ⟨_, List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩⟩

theorem Plan.owner (plan : Plan d w) (row : Row S) (h : row ∈ plan.rows) :
    row.shard.device = (d.placement.node row.shard.owner).val := by
  apply Storage.part_owner d.placement.toHom w.view
  rw [← plan.coverage]
  exact List.mem_map.mpr ⟨row, h, rfl⟩

theorem Plan.cells (plan : Plan d w) :
    (plan.rows.flatMap fun row => Storage.addresses row.shard) =
      ((Storage.cells (Storage.shards d.placement.toHom w.view.total)).drop w.view.first).take
        w.view.count := by
  rw [← Storage.parts_cells, ← plan.coverage, Storage.cells, List.flatMap_map]

theorem Plan.ranks_nodup (plan : Plan d w) : plan.ranks.Nodup := by
  rw [plan.membership]
  exact d.placement.participants_nodup _

theorem Plan.ordinary (plan : Plan d w) (single : w.right.group? = none) :
    w.user = .one plan.borrower ∧ plan.ranks = [d.placement.node plan.user] := by
  have picked := plan.chosen
  have one : w.user = .one plan.borrower := by
    cases h : w.user with
    | all =>
      have mode := plan.mode
      simp [Window.checkMode, h, single] at mode
      contradiction
    | one pid =>
      simp [Target.selected, Target.includes, h] at picked
      exact congrArg Target.one picked
  refine ⟨one, ?_⟩
  have only (r : Fin n) (hr : r ∈ plan.ranks) : r = d.placement.node plan.user := by
    rw [plan.membership] at hr
    obtain ⟨x, placed, chosen⟩ := (d.placement.mem_participants ..).mp hr
    simp [Target.selected, Target.includes, one, borrower] at chosen
    rw [← placed, d.injective chosen]
  have existsUser := plan.participates
  have nd := plan.ranks_nodup
  cases eq : plan.ranks with
  | nil => rw [eq] at existsUser; contradiction
  | cons r rs =>
    have ident := only r (by simp [eq])
    rw [eq] at nd
    cases rs with
    | nil => exact congrArg (fun x : Fin n => [x]) ident
    | cons a as =>
      have ha := only a (by simp [eq])
      exact ((List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl (ident.trans ha.symm)))).elim

theorem Plan.users (plan : Plan d w) :
    (plan.ranks.flatMap (w.user.localPids d)).Perm (w.user.pids d) := by
  rw [plan.membership]
  exact w.user.pid_partition d

def resolve (d : Protocol.Direct S n) (w : Window) (ranks : List (Fin n))
    (user : S.Node) (domains : Array Nat) (ss : List (Shard S)) (legacyRma : Bool) :
    Except String (List (Row S)) :=
  ss.mapM fun s => do return ⟨s, ← routeFor d w ranks user domains s legacyRma⟩

theorem resolve_spec (d : Protocol.Direct S n) (w : Window) (ranks : List (Fin n))
    (user : S.Node) (domains : Array Nat) (ss : List (Shard S)) (legacyRma : Bool)
    {rows : List (Row S)}
    (ok : resolve d w ranks user domains ss legacyRma = .ok rows) :
    rows.map Row.shard = ss ∧ ∀ row ∈ rows,
      routeFor d w ranks user domains row.shard legacyRma = .ok row.backend := by
  unfold resolve at ok
  induction ss generalizing rows with
  | nil =>
    change Except.ok [] = Except.ok rows at ok
    cases ok
    simp
  | cons s ss ih =>
    rw [List.mapM_cons] at ok
    cases hr : routeFor d w ranks user domains s legacyRma with
    | error => simp only [hr] at ok; contradiction
    | ok backend =>
      simp only [hr] at ok
      cases ht : resolve d w ranks user domains ss legacyRma with
      | error => unfold resolve at ht; rw [ht] at ok; contradiction
      | ok rest =>
        unfold resolve at ht
        rw [ht] at ok
        have eq : Row.mk s backend :: rest = rows := Except.ok.inj ok
        rw [← eq]
        obtain ⟨map, valid⟩ := ih ht
        refine ⟨by simp [map], ?_⟩
        intro row h
        rcases List.mem_cons.mp h with rfl | h
        · exact hr
        · exact valid row h

theorem Plan.reduction (plan : Plan d w) (row : Row S) (h : row ∈ plan.rows)
    (add : w.right.group?.isSome) :
    row.backend = additiveRoute plan.ranks (d.placement.node row.shard.owner) := by
  obtain ⟨_, _, valid⟩ := plan.realized
  have hr := valid row h
  unfold routeFor at hr
  simp [add] at hr
  split at hr <;> first | contradiction | exact (Except.ok.inj hr).symm

def prepare (d : Protocol.Direct S n) (id : Nat) (w : Window)
    (domains : Array Nat := #[]) (legacyRma := false) : Except String (Plan d w) := do
  match hmode : w.checkMode with
  | .error e => throw e
  | .ok () =>
    match huser : (S.nodes.list ()).find? (w.user.selected d) with
    | none => throw "window has no participants"
    | some user =>
      let ranks := w.user.active d
      let ss := Storage.parts d.placement.toHom w.view
      match h : resolve d w ranks user domains ss legacyRma with
      | .error _ => throw s!"window {id} cannot reach all owners via {repr w.route}"
      | .ok rows =>
        let spec := resolve_spec d w ranks user domains ss legacyRma h
        return ⟨user, List.find?_some huser, ranks, rows, rfl, spec.1, hmode,
          ⟨domains, legacyRma, spec.2⟩⟩

end Window
end LLVOS
