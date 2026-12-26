module

public import FinSystem.Placement

@[expose] public section

/-! One exchange uses one labeled outgoing edge and one incoming edge at
    every node. The source of the incoming edge is the inverse permutation.
    The proofs apply to any finite quiver, including loops and parallel edges. -/

namespace FinSystem

structure Exchange (S : FinSystem) where
  edge : S.Node → S.Edge
  source : S.Node → S.Node
  origin : ∀ x, S.src (edge x) = x
  receive_send : ∀ x, source (S.dst (edge x)) = x
  send_receive : ∀ y, S.dst (edge (source y)) = y

namespace Exchange

variable {S T : FinSystem}

def target (e : Exchange S) (x : S.Node) : S.Node := S.dst (e.edge x)

theorem matched (e : Exchange S) (x y : S.Node) :
    e.target x = y ↔ e.source y = x :=
  ⟨fun h => h ▸ e.receive_send x, fun h => h ▸ e.send_receive y⟩

/-- A zero-hop exchange still has exactly one logical source. -/
theorem unique_source (e : Exchange S) (y : S.Node) :
    ∃ x, e.target x = y ∧ ∀ z, e.target z = y → z = x :=
  ⟨e.source y, e.send_receive y, fun z h => ((e.matched z y).mp h).symm⟩

/-- The source IDs on each ordered physical peer pair. A source can be
    colocated with its destination. Such a pair is implemented by a copy. -/
def sends [DecidableEq T.Node] (e : Exchange S) (φ : Placement S T) (a b : T.Node) :=
  (φ.fiber a).filter fun x => decide (φ.node (e.target x) = b)

def receives [DecidableEq T.Node] (e : Exchange S) (φ : Placement S T) (a b : T.Node) :=
  ((φ.fiber b).map e.source).filter fun x => decide (φ.node x = a)

/-- Even if many logical channels use one peer pair, its two fibers
    enumerate exactly the same senders, with the same multiplicities. -/
theorem peer_perm [DecidableEq T.Node] (e : Exchange S) (φ : Placement S T) (a b : T.Node) :
    (e.sends φ a b).Perm (e.receives φ a b) := by
  have hin : ((φ.fiber b).map e.source).Nodup := by
    apply List.pairwise_map.mpr
    exact (φ.nodup b).imp fun {x y} h he =>
      h ((e.send_receive x).symm.trans ((congrArg e.target he).trans (e.send_receive y)))
  apply (List.perm_ext_iff_of_nodup
    (List.Pairwise.filter _ (φ.nodup a)) (List.Pairwise.filter _ hin)).mpr
  intro x
  simp only [List.mem_filter, List.mem_map, φ.mem_fiber, decide_eq_true_eq]
  constructor
  · exact fun ⟨ha, hb⟩ => ⟨⟨e.target x, hb, e.receive_send x⟩, ha⟩
  · rintro ⟨⟨y, hy, he⟩, ha⟩
    exact ⟨ha, ((e.matched x y).mpr he).symm ▸ hy⟩

/-- Posting in increasing logical source order gives exactly the same FIFO
    on both sides, including when the receiver's fiber is in a different order. -/
theorem peer_fifo [DecidableEq T.Node] (e : Exchange S) (φ : Placement S T)
    (pid : S.Node → Nat) (a b : T.Node) :
    ((e.sends φ a b).map pid).mergeSort = ((e.receives φ a b).map pid).mergeSort := by
  let left := (e.sends φ a b).map pid
  let right := (e.receives φ a b).map pid
  have sorted (xs : List Nat) : List.Pairwise (· ≤ ·) xs.mergeSort := by
    simpa using List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
      (by simp; omega) (by simp; omega) xs
  have perm : left.Perm right := (e.peer_perm φ a b).map pid
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
    (sorted left) (sorted right)
    ((List.mergeSort_perm left _).trans (perm.trans (List.mergeSort_perm right _).symm))

end Exchange

theorem Path.nil_of_empty {S : FinSystem} {x y : S.Node} (p : S.Path x y)
    (h : p.edges.length = 0) : y = x ∧ HEq p (Path.nil (S := S) x) := by
  cases p with
  | nil => exact ⟨rfl, HEq.rfl⟩
  | cons => simp [Path.edges] at h

/-- Flat has a unique path of length at most one between any endpoints.
    This connects endpoint-based CPU routing with the actual chosen path. -/
theorem direct_of_short {n : Nat} {x y : (flat n).Node} (p : (flat n).Path x y)
    (h : p.edges.length ≤ 1) : p = direct x y := by
  cases p with
  | nil x => exact (direct_self x).symm
  | cons edge tail =>
    have empty : tail.edges.length = 0 := by simpa [Path.edges] using h
    obtain ⟨rfl, eq⟩ := tail.nil_of_empty empty
    rw [eq_of_heq eq]
    rcases edge with ⟨⟨a,b⟩, ne⟩
    change a ≠ b at ne
    change Path.single (S := flat n) ⟨(a, b), ne⟩ = direct a b
    unfold direct
    exact (dite_eq_right (α := (flat n).Path a b)
      (t := fun h : a = b => h ▸ Path.nil (S := flat n) a)
      (e := fun h => Path.single (S := flat n) ⟨(a, b), h⟩) ne).symm

def Side.opposite : Side → Side
  | .prev => .next
  | .next => .prev

@[simp] theorem Side.opposite_opposite (s : Side) : s.opposite.opposite = s := by
  cases s <;> rfl

theorem neighbor_inverse {n : Nat} (i : Fin n) (s : Side) :
    neighbor (neighbor i s) s.opposite = i := by
  apply Fin.ext
  have h := i.isLt
  cases s with
  | prev =>
    change ((i.val + n - 1) % n + 1) % n = i.val
    rw [Nat.mod_add_mod, show i.val + n - 1 + 1 = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h]
  | next =>
    change ((i.val + 1) % n + n - 1) % n = i.val
    rw [show (i.val + 1) % n + n - 1 = (i.val + 1) % n + (n - 1) by omega,
        Nat.mod_add_mod, show i.val + 1 + (n - 1) = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h]

/-- The two sides use distinct edges even for a ring of one or two nodes. -/
def ringExchange (n : Nat) (s : Side) : Exchange (ring n) where
  edge i := (i, s)
  source i := neighbor i s.opposite
  origin _ := rfl
  receive_send i := neighbor_inverse i s
  send_receive i := by
    change neighbor (neighbor i s.opposite) s = i
    simpa using neighbor_inverse i s.opposite

end FinSystem
