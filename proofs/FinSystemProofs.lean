module

public import FinSystem
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan

@[expose] public section

/-! The categorical interface to the executable FinSystem definitions.
    Only the conversion from an arbitrary finite type to an enumeration
    requires a noncomputable choice of order. -/

open CategoryTheory CategoryTheory.Limits

namespace FinSystem

instance : Category.{0} FinSystem where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

def emptyIsInitial : IsInitial empty :=
  IsInitial.ofUniqueHom fromEmpty fun _ m => fromEmpty_unique m

def pointIsTerminal : IsTerminal point :=
  IsTerminal.ofUniqueHom toPoint fun _ m => toPoint_unique m

def sumIsCoproduct (S T : FinSystem) :
    IsColimit (BinaryCofan.mk (X := S) (Y := T) (P := sum S T) (inl S T) (inr S T)) := by
  apply BinaryCofan.isColimitMk (fun s => copair s.inl s.inr)
  · exact fun s => inl_copair s.inl s.inr
  · exact fun s => inr_copair s.inl s.inr
  · intro s m h₁ h₂
    rw [← h₁, ← h₂]
    exact (copair_unique m).symm

/-- Objects of the free category on S. -/
def Vertex (S : FinSystem) := S.Node

instance (S : FinSystem) : Category.{0} (Vertex S) where
  Hom := S.Path
  id := Path.nil
  comp := Path.append
  id_comp := Path.nil_append
  comp_id := Path.append_nil
  assoc := Path.append_assoc

variable {S T : FinSystem}

def Hom.toFunctor (F : Hom S T) : Vertex S ⥤ Vertex T where
  obj := F.node
  map := F.mapPath
  map_id _ := rfl
  map_comp p q := F.map_append p q

def restrictFunctor (Φ : Vertex S ⥤ Vertex T) : Hom S T :=
  ⟨Φ.obj, fun e => Φ.map (Path.single (S := S) e)⟩

theorem map_restrict (Φ : Vertex S ⥤ Vertex T) {x y : S.Node} (p : S.Path x y) :
    (restrictFunctor Φ).mapPath p = Φ.map p := by
  induction p with
  | nil x => exact (Φ.map_id x).symm
  | cons e p ih =>
    change Path.append (Φ.map (Path.single (S := S) e)) ((restrictFunctor Φ).mapPath p) = _
    rw [ih]
    exact (Φ.map_comp (Path.single (S := S) e) p).symm

/-- Restriction and extension are mutually inverse, even for cyclic systems. -/
def pathFunctorEquiv (S T : FinSystem) : Hom S T ≃ (Vertex S ⥤ Vertex T) where
  toFun := Hom.toFunctor
  invFun := restrictFunctor
  left_inv F := Hom.ext (fun _ => rfl) (fun e => heq_of_eq (F.map_single e))
  right_inv Φ := Functor.hext (fun _ => rfl) (fun _ _ p => heq_of_eq (map_restrict Φ p))

noncomputable section

def enumerate (X : FintypeCat.{0}) : Enumeration X :=
  letI := X.fintype
  ⟨fun _ => Finset.univ.toList, by simp, Finset.nodup_toList _⟩

def nodeSet (S : FinSystem) : FintypeCat.{0} :=
  letI : Fintype S.Node := ⟨⟨S.nodes.list (), S.nodes.nodup⟩, S.nodes.complete⟩
  FintypeCat.of S.Node

def forgetNodes : FinSystem ⥤ FintypeCat.{0} where
  obj := nodeSet
  map f := FintypeCat.homMk (Hom.node f)
  map_id _ := rfl
  map_comp _ _ := rfl

def discreteFunctor : FintypeCat.{0} ⥤ FinSystem where
  obj X := discrete (enumerate X)
  map {X Y} f := fromDiscrete (enumerate X) (T := discrete (enumerate Y)) f
  map_id _ := Hom.ext (fun _ => rfl) (fun e => nomatch e)
  map_comp _ _ := Hom.ext (fun _ => rfl) (fun e => nomatch e)

def discreteAdjunction : discreteFunctor ⊣ forgetNodes :=
  Adjunction.mkOfHomEquiv {
    homEquiv X S := {
      toFun F := FintypeCat.homMk (Hom.node F)
      invFun f := fromDiscrete (enumerate X) (T := S) f
      left_inv := fromDiscrete_node
      right_inv _ := rfl
    }
    homEquiv_naturality_left_symm _ _ := Hom.ext (fun _ => rfl) (fun e => nomatch e)
    homEquiv_naturality_right _ _ := rfl
  }

end
end FinSystem
