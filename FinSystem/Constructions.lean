module

public import FinSystem.Category

@[expose] public section

namespace FinSystem

/-- The discrete quiver has no channels, even between distinct nodes. -/
def discrete {α : Type} (xs : Enumeration α) : FinSystem :=
  ⟨α, Empty, xs, .empty, Empty.elim, Empty.elim⟩

def empty := discrete .empty
def point := discrete .unit

variable {S T U : FinSystem}

def fromDiscrete {α : Type} (xs : Enumeration α) (f : α → T.Node) :
    Hom (discrete xs) T :=
  ⟨f, fun e => nomatch e⟩

/-- A map out of a discrete system is fully determined by its node map. -/
@[simp] theorem fromDiscrete_node {α : Type} {xs : Enumeration α}
    (F : Hom (discrete xs) T) : fromDiscrete xs F.node = F := by
  cases F with
  | mk f r =>
    exact congrArg (Hom.mk (S := discrete xs) (T := T) f) (funext fun e => nomatch e)

def fromEmpty (S : FinSystem) : Hom empty S :=
  fromDiscrete .empty Empty.elim

theorem fromEmpty_unique (F : Hom empty S) : F = fromEmpty S := by
  have h : F.node = Empty.elim := funext fun e => nomatch e
  exact (fromDiscrete_node F).symm.trans (congrArg (fromDiscrete .empty) h)

def toPoint (S : FinSystem) : Hom S point :=
  ⟨fun _ => (), fun _ => Path.nil (S := point) ()⟩

private theorem point_path {a b : point.Node} (p : point.Path a b) : p = Path.nil (S := point) () := by
  cases p with
  | nil => rfl
  | cons e _ => exact Empty.elim e

theorem toPoint_unique (F : Hom S point) : F = toPoint S := by
  cases F with
  | mk f r =>
    have h : f = fun _ => () := funext fun _ => rfl
    subst f
    exact congrArg (Hom.mk (S := S) (T := point) (fun _ => ()))
      (funext fun e => point_path (r e))

/-- Tagged disjoint union. -/
def sum (S T : FinSystem) : FinSystem where
  Node := Sum S.Node T.Node
  Edge := Sum S.Edge T.Edge
  nodes := S.nodes.sum T.nodes
  edges := S.edges.sum T.edges
  src := Sum.map S.src T.src
  dst := Sum.map S.dst T.dst

def inl (S T : FinSystem) : Hom S (sum S T) :=
  ⟨Sum.inl, fun e => .single (S := sum S T) (.inl e)⟩

def inr (S T : FinSystem) : Hom T (sum S T) :=
  ⟨Sum.inr, fun e => .single (S := sum S T) (.inr e)⟩

def copair (F : Hom S U) (G : Hom T U) : Hom (sum S T) U where
  node := Sum.elim F.node G.node
  route
    | .inl e => F.route e
    | .inr e => G.route e

@[simp] theorem inl_copair (F : Hom S U) (G : Hom T U) :
    (inl S T).comp (copair F G) = F := by
  exact congrArg (Hom.mk (S := S) (T := U) F.node)
    (funext fun e => (copair F G).map_single (.inl e))

@[simp] theorem inr_copair (F : Hom S U) (G : Hom T U) :
    (inr S T).comp (copair F G) = G := by
  exact congrArg (Hom.mk (S := T) (T := U) G.node)
    (funext fun e => (copair F G).map_single (.inr e))

@[simp] theorem copair_unique (H : Hom (sum S T) U) :
    copair ((inl S T).comp H) ((inr S T).comp H) = H := by
  apply Hom.ext
  · intro x
    cases x <;> rfl
  · intro e
    cases e with
    | inl e => exact heq_of_eq (H.map_single (.inl e))
    | inr e => exact heq_of_eq (H.map_single (.inr e))

/-- The graph box product moves in exactly one coordinate per edge. -/
def box (S T : FinSystem) : FinSystem where
  Node := S.Node × T.Node
  Edge := Sum (S.Edge × T.Node) (S.Node × T.Edge)
  nodes := S.nodes.prod T.nodes
  edges := (S.edges.prod T.nodes).sum (S.nodes.prod T.edges)
  src := Sum.elim (fun (e,y) => (S.src e,y)) (fun (x,e) => (x,T.src e))
  dst := Sum.elim (fun (e,y) => (S.dst e,y)) (fun (x,e) => (x,T.dst e))

/-- Induced subgraph. An edge survives precisely when both endpoints do. -/
def induced (S : FinSystem) (p : S.Node → Prop) [DecidablePred p] : FinSystem where
  Node := { x // p x }
  Edge := { e // p (S.src e) ∧ p (S.dst e) }
  nodes := S.nodes.restrict p
  edges := S.edges.restrict _
  src e := ⟨S.src e.val, e.property.1⟩
  dst e := ⟨S.dst e.val, e.property.2⟩

def inclusion (S : FinSystem) (p : S.Node → Prop) [DecidablePred p] :
    Hom (S.induced p) S :=
  ⟨Subtype.val, fun e => .single e.val⟩

/-- Identify nodes by their class, retaining the identities of all edges. -/
def collapse (S : FinSystem) {α : Type} (classes : Enumeration α)
    (classOf : S.Node → α) : FinSystem :=
  ⟨α, S.Edge, classes, S.edges, classOf ∘ S.src, classOf ∘ S.dst⟩

def projection (S : FinSystem) {α : Type} (classes : Enumeration α)
    (classOf : S.Node → α) : Hom S (S.collapse classes classOf) :=
  ⟨classOf, fun e => .single (S := S.collapse classes classOf) e⟩

end FinSystem
