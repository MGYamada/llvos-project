module

public import LLVOS.Window.Epoch

@[expose] public section

/-! Endpoint semantics of the CPU window protocol. A transfer is one
    fragment use, before any adapter-specific splitting into MPI chunks.
    The site list records the provenance of a partial, never wire data. -/

namespace LLVOS.Window

open FinSystem Memory Storage
variable {S : FinSystem} {n : Nat} {d : Protocol.Direct S n} {ops : Array Op}

structure Transfer (n : Nat) where
  step : Nat
  handle : Nat
  region : Nat
  right : Right
  users : Target
  sites : List Nat
  ownerPid : Nat
  owner : Fin n
  participant : Fin n
  offset : Nat
  count : Nat
  backend : Backend
  /-- One modular partial or the source's unrounded floating leaves. -/
  contributionWords : Nat
  deriving DecidableEq, Repr

namespace Transfer

def source (x : Transfer n) : Fin n :=
  if x.right = .read then x.owner else x.participant

def target (x : Transfer n) : Fin n :=
  if x.right = .read then x.participant else x.owner

def path (x : Transfer n) : (flat n).Path x.source x.target :=
  direct x.source x.target

theorem path_length (x : Transfer n) :
    x.path.edges.length = if x.source = x.target then 0 else 1 := by
  suffices ∀ a b : Fin n, (direct a b).edges.length = if a = b then 0 else 1 from
    this x.source x.target
  intro a b
  by_cases h : a = b
  · subst b; simp [Path.edges]
  · simp [direct, h, Path.single, Path.edges, List.length]

/-- A mixed local/remote reduction row is marked messages in the ABI.
    The owner's own partial still takes the empty path. -/
def route (x : Transfer n) : Backend :=
  if x.source = x.target then .localView else x.backend

def project (xs : List (Transfer n)) (r : Nat) :=
  xs.filter fun x => x.source.val == r || x.target.val == r

def outgoing (xs : List (Transfer n)) (peer : Fin n) :=
  xs.filter fun x => x.target == peer && x.source != peer && x.route == .messages

def incoming (xs : List (Transfer n)) (peer : Fin n) :=
  xs.filter fun x => x.source == peer && x.target != peer && x.route == .messages

/-- Peer projections agree on whole ordered records, including the
    operation, handle, interval, participants and snapshot identities. -/
theorem fifo (xs : List (Transfer n)) (a b : Fin n) (ne : a ≠ b) :
    outgoing (project xs a.val) b = incoming (project xs b.val) a := by
  simp only [outgoing, incoming, project, List.filter_filter]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ← Fin.ext_iff]
  constructor
  · rintro ⟨⟨⟨ht, _⟩, rt⟩, hs | ha⟩
    · exact ⟨⟨⟨hs, ht ▸ Ne.symm ne⟩, rt⟩, Or.inr ht⟩
    · exact (ne (ha.symm.trans ht)).elim
  · rintro ⟨⟨⟨hs, _⟩, rt⟩, hb | ht⟩
    · exact (ne (hs.symm.trans hb)).elim
    · exact ⟨⟨⟨ht, hs ▸ ne⟩, rt⟩, Or.inl hs⟩

end Transfer

def Batch.move (b : Batch d) (step : Nat) (row : Row S) (r : Fin n) : Transfer n :=
  ⟨step, b.id, b.window.view.region, b.window.right, b.window.user, b.sites,
    d.index row.shard.owner, d.placement.node row.shard.owner, r,
    row.shard.bytes.start / 8, row.shard.bytes.length / 8, row.backend,
    if b.window.view.ty.isFloat && b.window.right.group?.isSome then
      b.sites.length * (b.window.user.localPids d r).length else 1⟩

def Batch.atStep (b : Batch d) (step : Nat) : List (Transfer n) :=
  b.plan.rows.flatMap fun row => b.plan.ranks.map (b.move step row)

def Batch.transfers (b : Batch d) : List (Transfer n) :=
  if b.window.right.group?.isSome then b.atStep b.commit else b.sites.flatMap b.atStep

def earlier (x y : Transfer n) : Bool :=
  x.step < y.step || (x.step == y.step && x.handle ≤ y.handle)

/-- Stable order preserves the descriptor order within a handle.
    Inspection may expand this product. Normal lowering keeps it factored. -/
def Schedule.transfers (s : Schedule d ops) : List (Transfer n) :=
  (s.batches.flatMap Batch.transfers).mergeSort earlier

def Schedule.movesAt (s : Schedule d ops) (r : Fin n) :=
  Transfer.project s.transfers r.val

theorem Schedule.fifo (s : Schedule d ops) (a b : Fin n) (ne : a ≠ b) :
    Transfer.outgoing (s.movesAt a) b = Transfer.incoming (s.movesAt b) a :=
  Transfer.fifo _ a b ne

/-- Ordinary operations transfer data at the issue site. A get reverses
    the data direction of a put between the same borrower and owner. -/
theorem Batch.ordinary_endpoints (b : Batch d) {x : Transfer n} (hx : x ∈ b.transfers)
    (ordinary : x.right.group? = none) :
    x.step ∈ b.sites ∧ x.users = .one b.plan.borrower ∧
    x.participant = d.placement.node b.plan.user ∧
    (∃ row ∈ b.plan.rows, x.owner.val = row.shard.device ∧ x.backend = row.backend) ∧
    ((x.right = .read ∧ x.source = x.owner ∧ x.target = x.participant) ∨
      (x.right = .write ∧ x.source = x.participant ∧ x.target = x.owner)) := by
  unfold transfers at hx
  split at hx
  · next add =>
      obtain ⟨row, _, hm⟩ := List.mem_flatMap.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
      have h : b.window.right.group? = none := ordinary
      rw [h] at add
      contradiction
  · obtain ⟨site, hs, hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨row, hr, here⟩ := List.mem_flatMap.mp hm
    obtain ⟨r, rank, rfl⟩ := List.mem_map.mp here
    have h : b.window.right.group? = none := ordinary
    obtain ⟨one, single⟩ := b.plan.ordinary h
    rw [single] at rank
    refine ⟨hs, one, List.mem_singleton.mp rank, ⟨row, hr, (b.plan.owner row hr).symm, rfl⟩, ?_⟩
    cases eq : b.window.right with
    | read | write => simp [move, Transfer.source, Transfer.target, eq]; rfl
    | accumulate => rw [eq] at h; contradiction

theorem Batch.reduction_target (b : Batch d) {x : Transfer n} (hx : x ∈ b.transfers)
    (add : x.right.group?.isSome = true) :
    x.step = b.commit ∧ x.target = x.owner ∧ x.source = x.participant ∧
      x.route = (if x.source = x.owner then .localView else .messages) ∧
      x.source ∈ b.plan.ranks ∧
      ∃ row ∈ b.plan.rows, x.ownerPid = d.index row.shard.owner ∧
        x.owner.val = row.shard.device := by
  unfold transfers at hx
  split at hx
  · next hg =>
      obtain ⟨row, hr, hrank⟩ := List.mem_flatMap.mp hx
      obtain ⟨r, h, rfl⟩ := List.mem_map.mp hrank
      have ne : b.window.right ≠ .read := by intro eq; rw [eq] at hg; contradiction
      have eq := b.plan.reduction row hr hg
      let owner : Fin n := d.placement.node row.shard.owner
      have src : (b.move b.commit row r).source = r := ite_eq_right ne
      have dst : (b.move b.commit row r).target = owner := ite_eq_right ne
      have route : (b.move b.commit row r).route =
          if r = owner then .localView else .messages := by
        rw [Transfer.route, src, dst]
        split
        · rfl
        · next far =>
            change row.backend = .messages
            rw [eq]
            unfold additiveRoute
            apply ite_eq_right
            intro only
            rw [only] at h
            exact far (List.mem_singleton.mp h)
      rw [src, dst]
      exact ⟨rfl, rfl, rfl, route, h, row, hr, rfl, (b.plan.owner row hr).symm⟩
  · next ordinary =>
      obtain ⟨step, _, atStep⟩ := List.mem_flatMap.mp hx
      obtain ⟨row, _, hrank⟩ := List.mem_flatMap.mp atStep
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrank
      exact (ordinary add).elim

theorem Schedule.reduction_target (s : Schedule d ops) {x : Transfer n}
    (hx : x ∈ s.transfers) (add : x.right.group?.isSome = true) :
    x.target = x.owner ∧ x.source = x.participant ∧
      x.route = (if x.source = x.owner then .localView else .messages) ∧
      ∃ b ∈ s.batches, x.step = b.commit ∧ x.source ∈ b.plan.ranks ∧
        ∃ row ∈ b.plan.rows, x.ownerPid = d.index row.shard.owner ∧
          x.owner.val = row.shard.device := by
  obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp ((List.mergeSort_perm _ earlier).mem_iff.mp hx)
  obtain ⟨t, owner, src, route, rank, row⟩ := b.reduction_target h add
  exact ⟨owner, src, route, b, hb, t, rank, row⟩

/-- One symbolic key per summand of the scalar sent by the source fiber.
    The receiving rank acts only on its own subrange of the allocation. -/
def Transfer.receive (d : Protocol.Direct S n) (region through : Nat) (a : Address)
    (x : Transfer n) : List Key :=
  if x.right.group?.isSome && x.region == region && x.step ≤ through then
    let words := (List.range' x.offset x.count).map (x.target.val, ·)
    if a ∈ words then requests x.sites (x.users.localPids d x.source) else []
  else []

theorem flatMap_congr {α β : Type} {xs : List α} {f g : α → List β}
    (eq : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  rw [List.flatMap_def, List.map_congr_left eq, ← List.flatMap_def]

theorem addresses_nodup (row : Row S) : (addresses row.shard).Nodup := by
  apply List.pairwise_map.mpr
  exact (List.nodup_range' 1).imp fun h eq => h (congrArg Prod.snd eq)

theorem Batch.receive_row (b : Batch d) (row : Row S) (hr : row ∈ b.plan.rows)
    (region through : Nat) (a : Address) (vis : visible region through b = true)
    (add : b.window.right.group?.isSome = true) :
    ((b.plan.ranks.map (b.move b.commit row)).flatMap (Transfer.receive d region through a)) =
      ((addresses row.shard).flatMap (fun here => if here = a then b.plan.partials b.sites else [])).flatten := by
  have ne : b.window.right ≠ .read := by intro eq; rw [eq] at add; contradiction
  obtain ⟨same, early⟩ := Bool.and_eq_true_iff.mp vis
  rw [once_at _ _ _ (addresses_nodup row), List.flatMap_map]
  have recv (r : Fin n) :
      Transfer.receive d region through a (b.move b.commit row r) =
        if a ∈ addresses row.shard then requests b.sites (b.window.user.localPids d r) else [] := by
    have src : (b.move b.commit row r).source = r := ite_eq_right ne
    have dst : (b.move b.commit row r).target.val = row.shard.device := by
      rw [Transfer.target]
      exact (congrArg Fin.val (ite_eq_right ne)).trans (b.plan.owner row hr).symm
    rw [Transfer.receive, src, dst]
    split
    · rfl
    · next h => exact (h (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨add, same⟩, early⟩)).elim
  simp only [recv]
  split
  · rfl
  · simp

theorem flatten_rows {α β : Type} (xs : List α) (f : α → List (List β)) :
    (xs.flatMap f).flatten = xs.flatMap fun x => (f x).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.flatten_append, ih]

theorem Batch.receive_eq (b : Batch d) (region through : Nat) (a : Address) :
    b.transfers.flatMap (Transfer.receive d region through a) =
      b.applied (visible region through) a := by
  unfold applied transfers
  by_cases add : b.window.right.group?.isSome = true
  · rw [ite_eq_left add, add, Bool.and_true, atStep, List.flatMap_assoc]
    split
    · next vis =>
        unfold Plan.atOwner
        rw [flatten_rows]
        apply flatMap_congr
        intro row hr
        exact b.receive_row row hr region through a vis add
    · next absent =>
        simp [Transfer.receive, move, add]
        intro _ _ _ _ same early
        exact (absent (by simp [visible, same, early])).elim
  · have no : b.window.right.group?.isSome = false := Bool.eq_false_iff.mpr add
    simp [no, atStep, Transfer.receive, move, List.flatMap_assoc]

theorem Transfer.receive_project (xs : List (Transfer n)) (d : Protocol.Direct S n)
    (region through : Nat) (a : Address) :
    (project xs a.1).flatMap (receive d region through a) =
      xs.flatMap (receive d region through a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold project at *
    rw [List.filter_cons, List.flatMap_cons]
    split
    · rw [List.flatMap_cons, ih]
    · next away =>
        have empty : receive d region through a x = [] := by
          have ne : x.target.val ≠ a.1 := fun he => away (by simp [he])
          unfold receive
          split
          · apply ite_eq_right
            intro hm
            obtain ⟨_, _, eq⟩ := List.mem_map.mp hm
            exact ne (congrArg Prod.fst eq)
          · rfl
        rw [empty, List.nil_append, ih]

/-- Replay only the local endpoint records at the queried owner. -/
def Schedule.received (s : Schedule d ops) (region through : Nat) (a : Address) :=
  (Transfer.project s.transfers a.1).flatMap (Transfer.receive d region through a)

theorem Schedule.replay (s : Schedule d ops) (region through : Nat) (a : Address) :
    (s.received region through a).Perm (s.appliedAt (visible region through) a) := by
  rw [received, Transfer.receive_project, transfers]
  refine ((List.mergeSort_perm _ earlier).flatMap_right _).trans ?_
  rw [List.flatMap_assoc]
  simp only [Batch.receive_eq, appliedAt]
  exact List.Perm.refl _

theorem Schedule.received_nodup (s : Schedule d ops) (region through : Nat) (a : Address) :
    (s.received region through a).Nodup :=
  (s.replay region through a).nodup_iff.mpr (s.no_duplicates _ _)

/-- End-to-end statement from a source instruction to the receiver's
    projected trace. A repeated value or PID at another site is a new key. -/
theorem Schedule.owner_exactly_once (s : Schedule d ops) {site id : Nat} {users : Target} {v : Arg}
    (src : ops[site]? = some (.memory (.add id users v))) :
    ∃ b ∈ s.batches, site ∈ b.sites ∧ b.id = id ∧ b.window.user = users ∧
      b.window.right.group?.isSome = true ∧ ops[b.opened]? = some (.memory (.borrow id b.window)) ∧
      b.opened < site ∧ site < b.closed ∧ b.closed ≤ b.commit ∧
      ∀ i < b.window.view.total, ∃ a,
        (cells (shards d.placement.toHom b.window.view.total))[i]? = some a ∧
        a.1 < n ∧ a.2 < capacity ((shards d.placement.toHom b.window.view.total).filter
          (·.device == a.1)) / 8 ∧
        ∀ pid region through,
          (s.received region through a).count (site, pid) =
            if b.window.view.region = region ∧ b.commit ≤ through ∧ pid ∈ users.pids d ∧
              b.window.view.first ≤ i ∧ i < b.window.view.stop then 1 else 0 := by
  obtain ⟨b, hb, hs, hid, hu, add, lo, hi⟩ := s.source src
  have h := s.valid_batch hb
  refine ⟨b, hb, hs, hid, hu, add, by rw [← hid]; exact h.1, lo, hi, h.close_le, ?_⟩
  intro i bound
  obtain ⟨a, loc⟩ := b.plan.allocated bound
  have fits := address_bounds d.placement.toHom b.window.view.total
    (List.mem_iff_getElem?.mpr ⟨i, loc⟩)
  refine ⟨a, loc, fits.1, fits.2, ?_⟩
  intro pid region through
  rw [(s.replay region through a).count_eq, s.exactly_once hb hs _ _ loc]
  simp [visible, add, hu, and_assoc]

theorem Schedule.delivery (s : Schedule d ops) (region through : Nat) (a : Address) :
    (s.received region through a).Perm (s.requested (visible region through) a) := by
  refine (s.replay region through a).trans ?_
  unfold appliedAt requested
  induction s.batches with
  | nil => exact .nil
  | cons b bs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, Batch.applied]
    apply List.Perm.append _ ih
    split
    · exact b.plan.delivery _ _
    · exact .nil

/-- The actual nested partial sums and the ungrouped keys replayed by
    the owner give the same modular increment for any snapshot function. -/
theorem Schedule.owner_value (s : Schedule d ops) (region through : Nat) (a : Address)
    (snapshot : Snapshot) (initial : UInt64) :
    s.applyTo (visible region through) a snapshot initial =
      initial + sumKeys snapshot (s.received region through a) := by
  rw [s.applyTo_eq]
  exact congrArg (initial + ·) (sumKeys_perm snapshot (s.delivery region through a).symm)

end LLVOS.Window
