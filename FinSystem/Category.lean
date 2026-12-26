module

public import FinSystem.Basic

@[expose] public section

/-! A placement and its route for each generating edge form a morphism.
    Substitution extends a route assignment uniquely to arbitrary paths. -/

namespace FinSystem

structure Hom (S T : FinSystem) where
  node : S.Node → T.Node
  route (e : S.Edge) : T.Path (node (S.src e)) (node (S.dst e))

namespace Hom

variable {S T U V : FinSystem}

theorem ext {F G : Hom S T} (hn : ∀ v, F.node v = G.node v)
    (hr : ∀ e, HEq (F.route e) (G.route e)) : F = G := by
  cases F with
  | mk f r =>
    cases G with
    | mk g s =>
      have h : f = g := funext hn
      subst g
      exact congrArg (Hom.mk (S := S) (T := T) f) (funext fun e => eq_of_heq (hr e))

def id (S : FinSystem) : Hom S S :=
  ⟨fun x => x, Path.single⟩

def mapPath (F : Hom S T) {a b : S.Node} :
    S.Path a b → T.Path (F.node a) (F.node b)
  | .nil _ => .nil _
  | .cons e p => (F.route e).append (F.mapPath p)

@[simp] theorem map_nil (F : Hom S T) (a : S.Node) :
    F.mapPath (.nil a) = .nil (F.node a) := rfl

@[simp] theorem map_single (F : Hom S T) (e : S.Edge) :
    F.mapPath (.single e) = F.route e := by
  simp [Path.single, mapPath]

theorem map_append (F : Hom S T) {a b c : S.Node} (p : S.Path a b) (q : S.Path b c) :
    F.mapPath (p.append q) = (F.mapPath p).append (F.mapPath q) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [Path.append, mapPath, ih, Path.append_assoc]

/-- Diagrammatic order. First place S on T, then T on U. -/
def comp (F : Hom S T) (G : Hom T U) : Hom S U :=
  ⟨fun x => G.node (F.node x), fun e => G.mapPath (F.route e)⟩

@[simp] theorem id_map {a b : S.Node} (p : S.Path a b) : (id S).mapPath p = p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    change Path.cons e ((id S).mapPath p) = _
    exact congrArg (Path.cons e) ih

theorem comp_map (F : Hom S T) (G : Hom T U) {a b : S.Node} (p : S.Path a b) :
    (F.comp G).mapPath p = G.mapPath (F.mapPath p) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    change (G.mapPath (F.route e)).append ((F.comp G).mapPath p) =
      G.mapPath ((F.route e).append (F.mapPath p))
    rw [ih, map_append]
    rfl

@[simp] theorem id_comp (F : Hom S T) : (id S).comp F = F := by
  unfold comp id
  simp

@[simp] theorem comp_id (F : Hom S T) : F.comp (id T) = F := by
  exact congrArg (Hom.mk (S := S) (T := T) F.node) (funext fun e => id_map (F.route e))

theorem assoc (F : Hom S T) (G : Hom T U) (H : Hom U V) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  exact congrArg (Hom.mk (S := S) (T := V) fun x => H.node (G.node (F.node x)))
    (funext fun e => (comp_map G H (F.route e)).symm)

end Hom
end FinSystem
