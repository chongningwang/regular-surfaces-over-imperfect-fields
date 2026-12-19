/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Affine.Localization
public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import TauCeti.AlgebraicGeometry.CartierDivisor.Excision

/-! # Factorial charts and regular surfaces -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace Surfaces.Red.Kummer

universe u

open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

variable {X U : Scheme.{u}} (k : Type u) [Field k]

/-- On a locally factorial affine surface the Chow classes are the Picard classes
of the coordinate ring. -/
def affineCycleEquiv [IsAffine U] [IsIntegral U] [IsNoetherian U]
    [U.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))]
    [∀ x : U, UniqueFactorizationMonoid (U.presheaf.stalk x)]
    (dim : topologicalKrullDim U = 2) :
    ChowGroup U 1 ≃+ Additive (CommRing.Pic Γ(U, ⊤)) :=
  (classGroupEquivChowGroup k (n := 2) dim).symm.trans
    ((weilClassGroupAddEquivLineBundleClass U).trans
      (LineBundleClass.equivPicOfIsAffine U).toAdditive)

variable [IsIntegral X] [IsNoetherian X] [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] (dim : topologicalKrullDim X = 2)
  [IsAffine U] [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j]

include k dim j in
/-- A single affine chart with factorial coordinate ring suffices even if the
surface has singularities along the boundary. -/
theorem picard_fg_of_factorial_chart [IsNormalScheme X]
    [UniqueFactorizationMonoid Γ(U, ⊤)] :
    Module.Finite ℤ (Additive (LineBundleClass X)) := by
  have := isIntegral_of_isOpenImmersion j
  have := isNoetherian_of_finiteType j
  let : U.Over (Spec (.of k)) := ⟨j ≫ (X ↘ Spec (.of k))⟩
  have : LocallyOfFiniteType (U ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (j ≫ (X ↘ Spec (.of k))))
  have du := (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
    (X ↘ Spec (.of k)) j.isOpenEmbedding).trans dim
  have : ∀ x : U, UniqueFactorizationMonoid (U.presheaf.stalk x) := by
    intro x
    let y : (⊤ : U.Opens) := ⟨x, trivial⟩
    let := TopCat.Presheaf.algebra_section_stalk U.presheaf y
    have := (isAffineOpen_top U).isLocalization_stalk y
    exact UniqueFactorizationMonoid.of_isLocalization
      ((isAffineOpen_top U).primeIdealOf y).asIdeal.primeCompl (U.presheaf.stalk y.val)
  let := UniqueFactorizationMonoid.toGCDMonoid Γ(U, ⊤)
  have : Subsingleton (ChowGroup U 1) := (affineCycleEquiv k du).toEquiv.subsingleton
  have fg := restrictedCycle_kernel_finite k dim j
  have top : (restrictedCycle k dim j).ker = ⊤ :=
    eq_top_iff.mpr fun _ _ ↦ LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
  rw [top] at fg
  exact Module.Finite.of_surjective (Submodule.topEquiv.toLinearMap) Submodule.topEquiv.surjective

include k dim j in
theorem finite_picard_of_factorial_chart [IsNormalScheme X]
    [UniqueFactorizationMonoid Γ(U, ⊤)] :
    Finite (LineBundleClass X ⧸ (powMonoidHom (α := LineBundleClass X) 2).range) := by
  have := picard_fg_of_factorial_chart k dim j
  exact finite_squares_iff.mpr (finiteDoubles_iff.mpr inferInstance)

include k dim j in
theorem finite_image_of_factorial_chart [IsNormalScheme X]
    [UniqueFactorizationMonoid Γ(U, ⊤)] (two : IsUnit (2 : Γ(X, ⊤))) :
    Finite (boundary X two).range :=
  (boundaryRange X two (etalePicard X)).finite_iff.mp
    (finite_picard_of_factorial_chart k dim j)

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
private theorem factorial_stalk [IsRegular X] (d : topologicalKrullDim X = 2) (x : X) :
    UniqueFactorizationMonoid (X.presheaf.stalk x) := by
  apply IsRegular.uniqueFactorizationMonoid_stalk
  have hx := TauCeti.coheight_le_topologicalKrullDim x
  rw [d] at hx
  exact WithBot.coe_le_coe.mp hx

include k dim j in
/-- On a regular surface the restriction image is all of the Chow group.
Thus one can work with the ordinary Picard group of any nonempty affine chart. -/
theorem finite_picard_iff_affine [IsRegular X] :
    Finite (LineBundleClass X ⧸ (powMonoidHom (α := LineBundleClass X) 2).range) ↔
      Finite (CommRing.Pic Γ(U, ⊤) ⧸ (powMonoidHom (α := CommRing.Pic Γ(U, ⊤)) 2).range) := by
  have := isIntegral_of_isOpenImmersion j
  have := isNoetherian_of_finiteType j
  let : U.Over (Spec (.of k)) := ⟨j ≫ (X ↘ Spec (.of k))⟩
  have : LocallyOfFiniteType (U ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (j ≫ (X ↘ Spec (.of k))))
  have du := (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
    (X ↘ Spec (.of k)) j.isOpenEmbedding).trans dim
  have := IsRegular.of_isOpenImmersion j
  have := factorial_stalk du
  have := factorial_stalk dim
  have := IsNormalScheme.of_uniqueFactorizationMonoid_stalk (X := X)
  let e := (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr
    (restrictedCycle_surjective k dim j))).toAddEquiv.trans (affineCycleEquiv k du)
  rw [finite_picard_iff_restricted k dim j, finite_squares_iff]
  exact ⟨fun h ↦ h.map (f := e.toAddMonoidHom) e.surjective,
    fun h ↦ h.map (f := e.symm.toAddMonoidHom) e.symm.surjective⟩

end Surfaces.Red.Kummer
