/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.GapFunction
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Opens

/-! # Reading local connecting classes on an open subscheme -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory

namespace Surfaces.Eff

universe u

namespace LocalBoundary

variable {X Y : Scheme.{u}}

def delta (U V W : X.Opens) (h : W ≤ U ⊔ V) (s : Γ(X, U ⊓ V)) :
    cohomologyOn (𝟙_ X.Modules) 1 W :=
  cohomologyOnRes _ 1 h (mayerVietorisδ (𝟙_ X.Modules) U V 0 1 rfl
    ((cohomologyOnZeroEquiv _ _).symm s))

def whole (U V : X.Opens) (h : ⊤ ≤ U ⊔ V) (s : Γ(X, U ⊓ V)) :
    Cohomology (𝟙_ X.Modules) 1 :=
  (cohomologyOnTopIso _ 1).hom (delta U V ⊤ h s)

def read (f : Y ⟶ X) (W : X.Opens) (e : ⊤ ≤ f ⁻¹ᵁ W)
    (z : cohomologyOn (𝟙_ X.Modules) 1 W) : Cohomology (𝟙_ Y.Modules) 1 :=
  cohomologyMapLinear (pullbackObjUnitIso f).hom 1
    ((cohomologyOnTopIso _ 1).hom (cohomologyOnRes _ 1 e
      (f.cohomologyOnPullback _ 1 W z)))

theorem read_injective (W : X.Opens) : Function.Injective (read W.ι W W.ι_preimage_self.ge) := by
  have hi : Function.Injective (cohomologyMapLinear (pullbackObjUnitIso W.ι).hom 1) := by
    apply Function.LeftInverse.injective (g := cohomologyMapLinear (pullbackObjUnitIso W.ι).inv 1)
    intro t
    rw [← LinearMap.comp_apply, ← cohomologyMapLinear_comp, Iso.hom_inv_id, cohomologyMapLinear_id]
    rfl
  intro x y e
  apply W.cohomologyOnPullbackι_injective (𝟙_ X.Modules) 1
  rw [Scheme.Opens.cohomologyOnPullbackι_apply, Scheme.Opens.cohomologyOnPullbackι_apply]
  exact (ConcreteCategory.bijective_of_isIso
    (cohomologyOnTopIso ((pullback W.ι).obj (𝟙_ X.Modules)) 1).hom).injective (hi e)

private theorem push (U V : X.Opens) (h : ⊤ ≤ U ⊔ V) {M N : X.Modules} (g : M ⟶ N)
    (z : cohomologyOn M 0 (U ⊓ V)) :
    cohomologyMapLinear g 1 ((cohomologyOnTopIso M 1).hom (cohomologyOnRes M 1 h
      (mayerVietorisδ M U V 0 1 rfl z))) =
    (cohomologyOnTopIso N 1).hom (cohomologyOnRes N 1 h
      (mayerVietorisδ N U V 0 1 rfl (cohomologyOnMap g 0 _ z))) := by
  rw [cohomologyMapLinear_apply, ← cohomologyOnTopIso_hom_cohomologyOnMap,
    cohomologyOnMap_cohomologyOnRes, cohomologyOnMap_mayerVietorisδ]

theorem read_delta (f : Y ⟶ X) (U V W : X.Opens) (h : W ≤ U ⊔ V) (e : ⊤ ≤ f ⁻¹ᵁ W)
    (s : Γ(X, U ⊓ V)) :
    read f W e (delta U V W h s) =
      whole (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) (e.trans (f.preimage_mono h)) (f.app _ s) := by
  rw [read, delta, ← ConcreteCategory.comp_apply (cohomologyOnRes _ 1 h),
    f.cohomologyOnRes_comp_cohomologyOnPullback, ConcreteCategory.comp_apply,
    f.cohomologyOnPullback_mayerVietorisδ]
  have eq := cohomologyOnRes_comp_apply ((pullback f).obj (𝟙_ X.Modules)) 1 e (f.preimage_mono h)
  erw [eq, push (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) _ (pullbackObjUnitIso f).hom]
  unfold whole delta
  apply congrArg ((cohomologyOnTopIso (𝟙_ Y.Modules) 1).hom)
  apply congrArg (cohomologyOnRes _ 1 (e.trans (f.preimage_mono h)))
  apply congrArg (mayerVietorisδ _ (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) 0 1 rfl)
  apply (cohomologyOnZeroEquiv (𝟙_ Y.Modules) (f ⁻¹ᵁ (U ⊓ V))).injective
  erw [cohomologyOnZeroEquiv_naturality _ (pullbackObjUnitIso f).hom,
    f.cohomologyOnZeroEquiv_cohomologyOnPullback _
    (U ⊓ V), AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, FiniteDuality.unit_pull]

private theorem mul_aux (M : X.Modules) (U V : X.Opens) (h : ⊤ ≤ U ⊔ V)
    (r : Γ(X, ⊤)) (z : cohomologyOn M 0 (U ⊓ V)) :
    (cohomologyOnTopIso M 1).hom (cohomologyOnRes M 1 h (mayerVietorisδ M U V 0 1 rfl (r • z))) =
    r • (cohomologyOnTopIso M 1).hom (cohomologyOnRes M 1 h (mayerVietorisδ M U V 0 1 rfl z)) := by
  simp only [← cohomologyOnResLinear_apply, ← mayerVietorisδLinear_apply, _root_.map_smul]
  erw [← cohomologyOnTopLinearEquiv_apply, ← cohomologyOnTopLinearEquiv_apply, _root_.map_smul]

theorem whole_mul (U V : X.Opens) (h : ⊤ ≤ U ⊔ V) (s : Γ(X, U ⊓ V)) (r : Γ(X, ⊤)) :
    whole U V h (X.presheaf.map (U ⊓ V).leTop.op r * s) = r • whole U V h s := by
  have eq : (cohomologyOnZeroEquiv (𝟙_ X.Modules) (U ⊓ V)).symm
      (X.presheaf.map (U ⊓ V).leTop.op r * s) =
      r • (cohomologyOnZeroEquiv (𝟙_ X.Modules) (U ⊓ V)).symm s := by
    apply (cohomologyOnZeroEquiv _ _).injective
    erw [cohomologyOnZeroEquiv_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    rfl
  unfold whole delta
  rw [eq]
  exact mul_aux _ U V h r _

theorem read_top (f : Y ⟶ X) (z : cohomologyOn (𝟙_ X.Modules) 1 ⊤) :
    read f ⊤ le_rfl z = cohomologyMapLinear (pullbackObjUnitIso f).hom 1
      (f.cohomologyPullback _ 1 ((cohomologyOnTopIso _ 1).hom z)) := by
  unfold read
  erw [cohomologyOnRes_refl, ConcreteCategory.id_apply,
    f.cohomologyOnTopIso_hom_cohomologyOnPullback]

end LocalBoundary

end Surfaces.Eff
