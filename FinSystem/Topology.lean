module

public import FinSystem.Constructions

@[expose] public section

namespace FinSystem

/-- A physical system with a direct link for each pair of distinct ranks.
    Its edge enumeration stays lazy, even for very large jobs. -/
def flat (n : Nat) : FinSystem where
  Node := Fin n
  Edge := { p : Fin n × Fin n // p.1 ≠ p.2 }
  nodes := .fin n
  edges := ((Enumeration.fin n).prod (.fin n)).restrict _
  src e := e.val.1
  dst e := e.val.2

def direct {n : Nat} (x y : Fin n) : (flat n).Path x y :=
  if h : x = y then h ▸ Path.nil (S := flat n) x
  else Path.single (S := flat n) ⟨(x, y), h⟩

@[simp] theorem direct_self {n : Nat} (x : Fin n) :
    direct x x = Path.nil (S := flat n) x := by simp [direct]

def toFlat {S : FinSystem} {n : Nat} (place : S.Node → Fin n) : Hom S (flat n) :=
  ⟨place, fun e => direct (place (S.src e)) (place (S.dst e))⟩

/-- Directions are distinct ports even on rings of size one or two. -/
inductive Side where
  | prev | next
  deriving Repr, DecidableEq

def sides : Enumeration Side where
  list _ := [.prev, .next]
  complete x := by cases x <;> simp
  nodup := by simp

def neighbor {n : Nat} (x : Fin n) : Side → Fin n
  | .prev => ⟨(x.val + n - 1) % n, Nat.mod_lt _ x.pos⟩
  | .next => ⟨(x.val + 1) % n, Nat.mod_lt _ x.pos⟩

def ring (n : Nat) : FinSystem where
  Node := Fin n
  Edge := Fin n × Side
  nodes := .fin n
  edges := (Enumeration.fin n).prod sides
  src := Prod.fst
  dst e := neighbor e.1 e.2

/-- Logical index i runs on rank i modulo the number of physical ranks. -/
def roundRobin (m n : Nat) (hn : 0 < n) : Hom (ring m) (flat n) :=
  toFlat (S := ring m) fun i => ⟨i.val % n, Nat.mod_lt _ hn⟩

/-- A nonperiodic axis omits wraparound edges. The MPI adapter must keep
    an empty slot for the missing direction in neighborhood collectives. -/
def axis (n : Nat) (periodic : Bool) : FinSystem where
  Node := Fin n
  Edge := { e : Fin n × Side //
    periodic = true ∨ (if e.2 = .prev then 0 < e.1.val else e.1.val + 1 < n) }
  nodes := .fin n
  edges := ((Enumeration.fin n).prod sides).restrict _
  src e := e.val.1
  dst e := neighbor e.val.1 e.val.2

def line (n : Nat) := axis n false
def grid (rows cols : Nat) (periodicRows periodicCols : Bool := false) :=
  box (axis rows periodicRows) (axis cols periodicCols)
def torus (rows cols : Nat) := box (ring rows) (ring cols)

def hypercube : Nat → FinSystem
  | 0 => point
  | d + 1 => box (hypercube d) (line 2)

/-- Complete binary tree in breadth-first order, with edges from parent to child. -/
def tree (n : Nat) : FinSystem where
  Node := Fin n
  Edge := { x : Fin n // 0 < x.val }
  nodes := .fin n
  edges := (Enumeration.fin n).restrict _
  src e := ⟨(e.val.val - 1) / 2, by have := e.val.isLt; omega⟩
  dst := Subtype.val

end FinSystem
