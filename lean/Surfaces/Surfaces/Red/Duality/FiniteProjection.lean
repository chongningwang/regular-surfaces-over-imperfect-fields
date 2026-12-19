/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward

/-! # Naturality in the vector bundle of the projection formula -/

public section
noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Functor.OplaxMonoidal
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace Surfaces.Red.FiniteProjection

universe u

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- Yoneda on a collection of test objects containing the two representing objects. -/
def represent {C : Type*} [Category* C] {A B : C} (P : C → Prop) (ha : P A) (hb : P B)
    (e : ∀ T, P T → (T ⟶ A) ≃ (T ⟶ B))
    (nat : ∀ {T U} (t : P T) (u : P U) (a : T ⟶ U) (b : U ⟶ A),
      e T t (a ≫ b) = a ≫ e U u b) : A ≅ B where
  hom := e A ha (𝟙 A)
  inv := (e B hb).symm (𝟙 B)
  hom_inv_id := by
    apply (e A ha).injective
    rw [nat ha hb, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← nat hb ha, Category.comp_id, Equiv.apply_symm_apply]

private def directHom (D P : X.Modules) [D.IsQuasicoherent] (N : Y.Modules) :
    (P ⟶ (pushforward f).obj ((ihom ((pullback f).obj D)).obj N)) ≃
      (P ⟶ (ihom D).obj ((pushforward f).obj N)) :=
  let adj := pullbackPushforwardAdjunction f
  ((adj.homEquiv _ _).symm.trans ((ihom.adjunction _).homEquiv _ _).symm).trans
    ((Iso.homCongr ((pullbackTensorLeftIso f D).app P).symm (Iso.refl N)).trans
      ((adj.homEquiv _ _).trans ((ihom.adjunction D).homEquiv _ _)))

private theorem directHom_apply (D P : X.Modules) [D.IsQuasicoherent] (N : Y.Modules)
    (a : P ⟶ (pushforward f).obj ((ihom ((pullback f).obj D)).obj N)) :
    directHom f D P N a =
      curry ((pullbackPushforwardAdjunction f).homEquiv _ _
        (δ (pullback f) D P ≫
          uncurry (((pullbackPushforwardAdjunction f).homEquiv _ _).symm a))) := by
  simp only [directHom, Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.app_hom,
    Iso.refl_hom, Category.comp_id, pullbackTensorLeftIso_hom_app, homEquiv_apply_eq,
    homEquiv_symm_apply_eq]
  rfl

/-- Internal Hom out of a pullback commutes with direct image. -/
def direct (D : X.Modules) [D.IsQuasicoherent] (N : Y.Modules) :
    (pushforward f).obj ((ihom ((pullback f).obj D)).obj N) ≅
      (ihom D).obj ((pushforward f).obj N) :=
  represent (fun _ ↦ True) trivial trivial (fun P _ ↦ directHom f D P N) (by
    intro T U _ _ a b
    rw [directHom_apply, directHom_apply, Adjunction.homEquiv_naturality_left_symm,
      uncurry_natural_left, ← curry_natural_left, ← Adjunction.homEquiv_naturality_left]
    rw [δ_natural_right_assoc])

@[reassoc]
theorem direct_natural {D E : X.Modules} [D.IsQuasicoherent] [E.IsQuasicoherent]
    (a : D ⟶ E) (N : Y.Modules) :
    (pushforward f).map ((pre ((pullback f).map a)).app N) ≫ (direct f D N).hom =
      (direct f E N).hom ≫ (pre a).app ((pushforward f).obj N) := by
  change _ ≫ directHom f D _ N (𝟙 _) = directHom f E _ N (𝟙 _) ≫ _
  rw [directHom_apply, directHom_apply, ← curry_natural_left, curry_pre_app,
    ← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
  rw [← δ_natural_right_assoc, ← δ_natural_left_assoc, ← uncurry_natural_left,
    Adjunction.homEquiv_symm_id, Adjunction.counit_naturality, uncurry_pre_app,
    Adjunction.homEquiv_symm_id]

variable {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalClosed C]

theorem dual_natural {D E : C} (a : D ⟶ E) (Z : C) :
    (pre a).app (𝟙_ C) ▷ Z ≫ (dualTensorIhom D).app Z =
      (dualTensorIhom E).app Z ≫ (pre a).app Z := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre_app, dualTensorIhom_app, dualTensorIhom_app,
    uncurry_curry, uncurry_curry]
  simp only [associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, id_tensor_pre_app_comp_ev]


local instance (E : FiniteLocallyFreeSheaf X) :
    IsIso (dualTensorIhom (C := X.Modules) E.obj) :=
  Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree E.obj

/-- The projection formula for an internal-Hom dual. -/
def projectDual (D : FiniteLocallyFreeSheaf X) :
    (pushforward f).obj ((pullback f).obj ((ihom D.obj).obj (𝟙_ X.Modules))) ≅
      (ihom D.obj).obj (𝟙_ X.Modules) ⊗ (pushforward f).obj ((pullback f).obj (𝟙_ X.Modules)) :=
  (pushforward f).mapIso ((FiniteLocallyFreeSheaf.pullbackIhomIso D f).app (𝟙_ X.Modules)) ≪≫
    direct f D.obj _ ≪≫ ((asIso (dualTensorIhom D.obj)).app _).symm

@[reassoc]
theorem projectDual_natural (D E : FiniteLocallyFreeSheaf X) (a : D.obj ⟶ E.obj) :
    (pushforward f).map ((pullback f).map ((pre a).app (𝟙_ X.Modules))) ≫
      (projectDual f D).hom =
    (projectDual f E).hom ≫ (pre a).app (𝟙_ X.Modules) ▷
      (pushforward f).obj ((pullback f).obj (𝟙_ X.Modules)) := by
  simp only [projectDual, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    FiniteLocallyFreeSheaf.pullbackIhomIso_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, pullback_map_pre_app_comp_pullbackIhomComparison_app,
    Functor.map_comp, Category.assoc, direct_natural_assoc]
  simp only [Iso.symm_hom, Iso.app_inv, asIso_inv]
  rw [← cancel_mono ((dualTensorIhom D.obj).app _)]
  simp only [Category.assoc, dual_natural, NatIso.isIso_inv_app, IsIso.inv_hom_id,
    IsIso.inv_hom_id_assoc, Category.comp_id]

def project (E : FiniteLocallyFreeSheaf X) :
    (pushforward f).obj ((pullback f).obj E.obj) ≅
      E.obj ⊗ (pushforward f).obj (𝟙_ Y.Modules) :=
  let i := (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso (FiniteLocallyFreeSheaf.evalIso E)
  (pushforward f).mapIso ((pullback f).mapIso i) ≪≫
    projectDual f (FiniteLocallyFreeSheaf.dual E) ≪≫
    tensorIso i.symm ((pushforward f).mapIso (pullbackObjUnitIso f))

theorem project_natural (E F : FiniteLocallyFreeSheaf X) (a : E.obj ⟶ F.obj) :
    (pushforward f).map ((pullback f).map a) ≫ (project f F).hom =
      (project f E).hom ≫ a ▷ (pushforward f).obj (𝟙_ Y.Modules) := by
  let i := (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso (FiniteLocallyFreeSheaf.evalIso E)
  let j := (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso (FiniteLocallyFreeSheaf.evalIso F)
  let b : (FiniteLocallyFreeSheaf.dual F).obj ⟶ (FiniteLocallyFreeSheaf.dual E).obj :=
    (pre a).app (𝟙_ X.Modules)
  have nat : a ≫ j.hom = i.hom ≫ (pre b).app (𝟙_ X.Modules) := by
    change a ≫ (FiniteLocallyFreeSheaf.evalIso F).hom.hom =
      (FiniteLocallyFreeSheaf.evalIso E).hom.hom ≫ _
    rw [FiniteLocallyFreeSheaf.evalIso_hom_hom, FiniteLocallyFreeSheaf.evalIso_hom_hom]
    exact doubleDualMap_naturality a
  have eq : (pre b).app (𝟙_ X.Modules) ≫ j.inv = i.inv ≫ a := by
    rw [← cancel_epi i.hom, ← Category.assoc, ← nat, Category.assoc, j.hom_inv_id]
    erw [Category.comp_id, Iso.hom_inv_id_assoc]
  change _ ≫ (pushforward f).map ((pullback f).map j.hom) ≫ (projectDual f _).hom ≫
      (j.inv ⊗ₘ _) = ((pushforward f).map ((pullback f).map i.hom) ≫
        (projectDual f _).hom ≫ (i.inv ⊗ₘ _)) ≫ _
  rw [← Functor.map_comp_assoc, ← Functor.map_comp, nat, Functor.map_comp, Functor.map_comp,
    Category.assoc, projectDual_natural_assoc f (FiniteLocallyFreeSheaf.dual F)
      (FiniteLocallyFreeSheaf.dual E) b, whiskerRight_comp_tensorHom, eq, Category.assoc,
    Category.assoc, tensorHom_comp_whiskerRight]

end Surfaces.Red.FiniteProjection
