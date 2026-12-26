/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SteinFactorization
public import Surfaces.Red.Models.Local.ChartShrink
public import Surfaces.Red.Models.Resolution.Descent
public import TauCeti.AlgebraicGeometry.Chow
public import TauCeti.AlgebraicGeometry.Birational.Irreducible

/-! # Contractions from normalization and projective modifications -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open AlgebraicGeometry.Scheme.IdealSheafData

namespace Surfaces.Eff.Stein

universe u

variable {X Y : Scheme.{u}}

/-- Basic opens inside inverse images of affine charts form a basis on the
relative normalization. Red computes the regular functions on these charts. -/
theorem contraction (f : X ⟶ Y) [IsProper f] [IsProper f.toNormalization] :
    IsContraction f.toNormalization where
  isIso_app U := by
    let S := {V : f.normalization.Opens // IsIso (f.toNormalization.app V)}
    refine f.toNormalization.isIso_app_of_isBasis (B := fun i : S ↦ i.val)
      (TopologicalSpace.Opens.isBasis_iff_nbhd.mpr ?_) (fun i ↦ i.property) U
    intro V x hx
    obtain ⟨W, hw, mem, -⟩ := exists_isAffineOpen_mem_and_subset
      (show f.fromNormalization x ∈ ⊤ from trivial)
    have aff := hw.preimage f.fromNormalization
    have := LinearSystem.functions f hw
    obtain ⟨r, le, hit⟩ := aff.exists_basicOpen_le ⟨x, hx⟩ mem
    exact ⟨_, ⟨⟨_, LinearSystem.basic_iso f.toNormalization aff r⟩, rfl⟩, hit, le⟩

/-- Reduction of a modification is still a modification over a reduced base. -/
theorem reduce_comp [IsReduced X] (p : Y ⟶ X) [IsModification p]
    {Z : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] [Surjective i] :
    IsModification (i ≫ p) := by
  obtain ⟨U, d, pre, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := p)
  have := isReduced_of_isOpenImmersion U.ι
  have := isReduced_of_isOpenImmersion (p ∣_ U)
  have : Surjective (i ∣_ p ⁻¹ᵁ U) := IsZariskiLocalAtTarget.restrict ‹Surjective i› _
  have := isIso_of_isClosedImmersion_of_surjective (i ∣_ p ⁻¹ᵁ U)
  refine IsModification.of_witness _ (U := U) ⟨d, ?_, ?_⟩
  · exact pre.preimage (i.isClosedEmbedding.isEmbedding.isOpenEmbedding_of_surjective
      i.surjective).isOpenMap
  · rw [morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ this iso

theorem projective_cover {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsIntegral X] [IsNormalScheme X] (f : X ⟶ Spec (.of R)) [IsProper f] :
    ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of R))) (q : Z ⟶ X),
      IsContraction q ∧ Surjective q ∧ Z.IsProjectiveOver R ∧ (Z ↘ Spec (.of R)) = q ≫ f := by
  obtain ⟨Y, over, p, modif, sur, proj, eq⟩ := exists_projectiveModification f
  have : IrreducibleSpace Y := (IsModification.birational p).irreducibleSpace
  let I := vanishingIdeal (⊤ : TopologicalSpace.Closeds Y)
  have : IsIntegral I.subscheme :=
    isIntegral_subscheme_vanishingIdeal (IrreducibleSpace.isIrreducible_univ _)
  have : Surjective I.subschemeι := by
    constructor
    rw [← Set.range_eq_univ, I.range_subschemeι, coe_support_vanishingIdeal]
    rfl
  have := reduce_comp p I.subschemeι
  let _ : I.subscheme.Over (Spec (.of R)) := ⟨I.subschemeι ≫ Y ↘ Spec (.of R)⟩
  have : I.subschemeι.IsOver (Spec (.of R)) := ⟨rfl⟩
  refine ⟨_, inferInstance, I.subschemeι ≫ p, Modification.contraction _, inferInstance,
    Scheme.IsProjectiveOver.of_isClosedImmersion R I.subschemeι, ?_⟩
  rw [Category.assoc, ← eq]
  rfl

end Surfaces.Eff.Stein
