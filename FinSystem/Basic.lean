module

@[expose] public section

/-! A finite system is a directed multigraph with executable enumerations.
    Enumerate only on request. In particular, a point-to-point route into a
    flat target must not allocate the complete edge list. -/

namespace FinSystem

/-- Evidence of finiteness that also works in an executable. -/
structure Enumeration (α : Type) where
  list : Unit → List α
  complete : ∀ x, x ∈ list ()
  nodup : (list ()).Nodup

namespace Enumeration

variable {α β : Type}

def empty : Enumeration Empty where
  list _ := []
  complete x := nomatch x
  nodup := .nil

def unit : Enumeration Unit where
  list _ := [()]
  complete := by simp
  nodup := by simp

def fin (n : Nat) : Enumeration (Fin n) where
  list _ := List.finRange n
  complete := List.mem_finRange
  nodup := List.nodup_finRange n

def sum (a : Enumeration α) (b : Enumeration β) : Enumeration (Sum α β) where
  list _ := (a.list ()).map Sum.inl ++ (b.list ()).map Sum.inr
  complete x := by
    cases x <;> simp [a.complete, b.complete]
  nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr ?_, List.pairwise_map.mpr ?_, ?_⟩
    · exact a.nodup.imp fun h he => h (Sum.inl.inj he)
    · exact b.nodup.imp fun h he => h (Sum.inr.inj he)
    · simp

def prod (a : Enumeration α) (b : Enumeration β) : Enumeration (α × β) where
  list _ := (a.list ()).flatMap fun x => (b.list ()).map (x, ·)
  complete x := List.mem_flatMap.mpr
    ⟨x.1, a.complete _, List.mem_map.mpr ⟨x.2, b.complete _, rfl⟩⟩
  nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      exact List.pairwise_map.mpr (b.nodup.imp fun h he => h (congrArg Prod.snd he))
    · apply a.nodup.imp
      intro x y h u hu v hv
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
      exact fun he => h (congrArg Prod.fst he)

def restrict (a : Enumeration α) (p : α → Prop) [DecidablePred p] :
    Enumeration {x // p x} where
  list _ := (a.list ()).filterMap fun x => if h : p x then some ⟨x, h⟩ else none
  complete x := List.mem_filterMap.mpr ⟨x.val, a.complete _, by simp [x.property]⟩
  nodup := by
    apply List.Pairwise.filterMap _ _ a.nodup
    intro x y h u hu v hv
    simp at hu hv
    obtain ⟨_, rfl⟩ := hu
    obtain ⟨_, rfl⟩ := hv
    exact fun he => h (congrArg Subtype.val he)

end Enumeration
end FinSystem

/-- A finite quiver. Nodes and edges may be arbitrary finite types, including
    types with no elements. The edge identity distinguishes parallel links. -/
structure FinSystem where
  Node : Type
  Edge : Type
  nodes : FinSystem.Enumeration Node
  edges : FinSystem.Enumeration Edge
  src : Edge → Node
  dst : Edge → Node

namespace FinSystem

/-- A path includes its endpoints in its type. -/
inductive Path (S : FinSystem) : S.Node → S.Node → Type where
  | nil (x : S.Node) : Path S x x
  | cons (e : S.Edge) {z : S.Node} : Path S (S.dst e) z → Path S (S.src e) z

namespace Path

variable {S : FinSystem} {a b c d : S.Node}

def single (e : S.Edge) : S.Path (S.src e) (S.dst e) := .cons e (.nil _)

def append {a b c : S.Node} : S.Path a b → S.Path b c → S.Path a c
  | .nil _, q => q
  | .cons e p, q => .cons e (p.append q)

def edges {a b : S.Node} : S.Path a b → List S.Edge
  | .nil _ => []
  | .cons e p => e :: p.edges

@[simp] theorem nil_append (p : S.Path a b) : (Path.nil a).append p = p := rfl

@[simp] theorem append_nil (p : S.Path a b) : p.append (.nil b) = p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [append, ih]

theorem append_assoc (p : S.Path a b) (q : S.Path b c) (r : S.Path c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [append, ih]

@[simp] theorem edges_append (p : S.Path a b) (q : S.Path b c) :
    (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [append, edges, ih]

end Path
end FinSystem
