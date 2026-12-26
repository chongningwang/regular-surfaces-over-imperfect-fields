/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowupStalk
public import Surfaces.Eff.DirectImage
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing

/-! # First cohomology of exceptional subschemes and two-generator blowups -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules

namespace Surfaces.Eff

universe u

variable {X Y : Scheme.{u}}

/-- The local vanishing condition in the definition of a rational surface singularity.
Apply it to the spectrum of the normal two-dimensional local ring. -/
@[expose] def RationalModifications (X : Scheme.{u}) : Prop :=
  ∀ {W : Scheme.{u}} [IsIntegral W] [IsNormalScheme W]
    (π : W ⟶ X) [IsModification π], Subsingleton (Cohomology (unit W) 1)

/-- Closed subschemes inherit structure sheaf vanishing if the ideal has no H². -/
theorem closed_h1 (i : Y ⟶ X) [IsClosedImmersion i]
    (van : Subsingleton (Cohomology (unit X) 1))
    (dim : Subsingleton (Cohomology i.ker.sheaf 2)) :
    Subsingleton (Cohomology (unit Y) 1) := by
  have iso := contraction_pushforward i.toImage i.imageι
  rw [i.toImage_imageι] at iso
  obtain ⟨e⟩ := iso
  have hz : Subsingleton (Cohomology i.ker.pushforwardSubscheme 1) :=
    subsingleton_cohomology_X₃ i.ker.shortExact_toPushforwardSubscheme 1 2 rfl van dim
  let a := (cohomologyPushforwardIso i (unit Y) 1).symm ≪≫ (cohomologyFunctor X 1).mapIso e
  exact ⟨fun _ _ ↦ (ConcreteCategory.bijective_of_isIso a.hom).injective (hz.elim _ _)⟩

/-- Every closed subscheme, including a thickened exceptional cycle, on such a model
has vanishing H¹. Two affine charts suffice for the degree-two bound. -/
theorem RationalModifications.closed_h1 (h : RationalModifications X)
    [IsIntegral Y] [IsNormalScheme Y] [Y.IsSeparated] (π : Y ⟶ X) [IsModification π]
    {U V : Y.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V) (cover : U ⊔ V = ⊤)
    {Z : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] :
    Subsingleton (Cohomology (unit Z) 1) :=
  Eff.closed_h1 i (h π)
    (subsingleton_cohomology_of_two_le_of_isAffineOpen i.ker.sheaf hu hv (hu.inf hv)
      cover 2 le_rfl)

namespace PointBlowup

variable {R : Type u} [CommRing R]

/-- Any closed subscheme of a projective line over an affine base has vanishing H¹. -/
theorem projectiveLine_closed_h1 (i : Y ⟶ projectiveLine R) [IsClosedImmersion i] :
    Subsingleton (Cohomology (unit Y) 1) := by
  let b := Pi.basisFun R (Fin 2)
  apply closed_h1 i
  · have hz := b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (m := 0) (by simp) (q := 1) one_pos
    let e := (cohomologyFunctor (projectiveLine R) 1).mapIso
      (Proj.unitIsoTwistingSheafZero (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)))
    exact ⟨fun _ _ ↦ (ConcreteCategory.bijective_of_isIso e.hom).injective (hz.elim _ _)⟩
  · exact b.subsingleton_cohomology_proj_of_card_le i.ker.sheaf 2 (by simp)

/-- The affine blowup of any two-generated ideal has vanishing first cohomology. -/
theorem two_generators_h1 {I : Ideal R} {s : Fin 2 → R} (hs : Ideal.span (Set.range s) = I) :
    Subsingleton (Cohomology (unit (Proj (reesAlgebra.grade I))) 1) := by
  obtain ⟨i, _, -⟩ := embedding hs
  exact projectiveLine_closed_h1 i

/-- The closed-point blowup of a regular local surface is acyclic in degree one. -/
theorem regular_local_h1 [IsRegularLocalRing R] (dim : ringKrullDim R = 2) :
    Subsingleton (Cohomology (unit (Proj (reesAlgebra.grade (IsLocalRing.maximalIdeal R)))) 1) := by
  obtain ⟨s, hs⟩ := parameters dim
  exact two_generators_h1 hs

end PointBlowup

end Surfaces.Eff
