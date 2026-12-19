/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Adjunction
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import Mathlib.CategoryTheory.Adjunction.Mates

/-! # Twisting finite adjunction by a line bundle -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Red.Canonical

universe u v

section Abstract

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {P : D ⥤ C}
  {R : D} {I : C}

/-- Transport a representing object across equivalences intertwining the functor. -/
theorem twist (X : C ≌ C) (Y : D ≌ D) (ρ : P ⋙ X.functor ≅ Y.functor ⋙ P)
    {L : C} (e : X.inverse.obj I ≅ L)
    (tr : P.obj R ⟶ I) (bij : ∀ M, Function.Bijective (fun b : M ⟶ R ↦ P.map b ≫ tr)) :
    ∃ t : P.obj (Y.inverse.obj R) ⟶ L,
      ∀ M, Function.Bijective (fun b : M ⟶ Y.inverse.obj R ↦ P.map b ≫ t) := by
  let F (M : D) : (M ⟶ Y.inverse.obj R) ≃ (P.obj M ⟶ L) :=
    (Y.toAdjunction.homEquiv M R).symm.trans <|
      (Equiv.ofBijective _ (bij (Y.functor.obj M))).trans <|
        (Iso.homCongr (ρ.app M).symm (Iso.refl I)).trans <|
          (X.toAdjunction.homEquiv (P.obj M) I).trans <|
            Iso.homCongr (Iso.refl _) e
  refine ⟨F _ (𝟙 _), fun M ↦ ?_⟩
  suffices eq : (fun b : M ⟶ Y.inverse.obj R ↦ P.map b ≫ F _ (𝟙 _)) = F M by
    rw [eq]
    exact (F M).bijective
  funext b
  have nat : X.functor.map (P.map b) ≫ ρ.hom.app _ =
      ρ.hom.app _ ≫ P.map (Y.functor.map b) := ρ.hom.naturality b
  have eq : (Y.toAdjunction.homEquiv M R).symm b =
      Y.functor.map b ≫ (Y.toAdjunction.homEquiv _ R).symm (𝟙 _) := by
    simpa only [Category.comp_id] using
      Y.toAdjunction.homEquiv_naturality_left_symm b (𝟙 _)
  simp only [F, Equiv.trans_apply, Equiv.ofBijective_apply, Iso.homCongr_apply,
    Iso.symm_inv, Iso.app_hom, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rw [← Category.assoc, ← X.toAdjunction.homEquiv_naturality_left, eq, Functor.map_comp,
    ← Category.assoc, nat]
  simp only [Category.assoc]

end Abstract

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (L : InvertibleSheaf X)

/-- Projection formula for twisting by the inverse of a line bundle.
This follows by taking right adjoints of the tensor comparison for pullback. -/
def projectionTwist :
    pushforward f ⋙ L.tensorRightDualEquivalence.functor ≅
      ((InvertibleSheaf.pullback f).obj L).tensorRightDualEquivalence.functor ⋙ pushforward f := by
  refine conjugateIsoEquiv
    (L.tensorRightDualEquivalence.symm.toAdjunction.comp (pullbackPushforwardAdjunction f))
    ((pullbackPushforwardAdjunction f).comp
      ((InvertibleSheaf.pullback f).obj L).tensorRightDualEquivalence.symm.toAdjunction) ?_
  simp only [Equivalence.symm_functor, InvertibleSheaf.tensorRightDualEquivalence_inverse,
    InvertibleSheaf.pullback_obj_obj]
  exact (NatIso.ofComponents
    (fun M ↦ asIso (Functor.OplaxMonoidal.δ (pullback f) M L.obj))
    (fun _ ↦ (Functor.OplaxMonoidal.δ_natural_left _ _ _).symm)).symm

theorem twisted_adjunction {R : Y.Modules} (tr : (pushforward f).obj R ⟶ unit X)
    (bij : ∀ M, Function.Bijective (fun b : M ⟶ R ↦ (pushforward f).map b ≫ tr)) :
    ∃ t : (pushforward f).obj (R ⊗ (pullback f).obj L.obj) ⟶ L.obj, ∀ M,
      Function.Bijective (fun b : M ⟶ R ⊗ (pullback f).obj L.obj ↦
        (pushforward f).map b ≫ t) := by
  have e : L.tensorRightDualEquivalence.inverse.obj (unit X) ≅ L.obj := by
    rw [InvertibleSheaf.tensorRightDualEquivalence_inverse]
    exact λ_ L.obj
  have h := twist _ _ (projectionTwist f L) e tr bij
  rw [InvertibleSheaf.tensorRightDualEquivalence_inverse,
    InvertibleSheaf.pullback_obj_obj] at h
  exact h

end Surfaces.Red.Canonical
