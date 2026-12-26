/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.PuncturedBlowup
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-! # The blowup of a primary slice is an integral scheme of dimension two -/

public section
noncomputable section
namespace Surfaces.Geonormal.Taylor

open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData TauCeti.IsLocalRing

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  {J : Ideal R}

/-- The complement of the exceptional divisor lies over the puncture. Its
schematic density descends reducedness and its density descends irreducibility. -/
theorem slice_blowup_integral (dim : ringKrullDim R = 2)
    (rad : J.radical = IsLocalRing.maximalIdeal R) : IsIntegral (sliceCenter J).blowup := by
  let I := sliceCenter J
  let U := puncturedSpectrum R
  let V := I.blowupToBase ⁻¹ᵁ U
  have nonempty : Nonempty U :=
    (nonempty_puncturedSpectrum_iff R).mpr (by rw [dim]; norm_num)
  have iso := slice_blowup_iso rad
  have integral : IsIntegral V.toScheme :=
    IsIntegral.of_isIso (inv (I.blowupToBase ∣_ U))
  have eq : (I.comap I.blowupToBase).support.compl = V := by
    rw [compl_support_comap]
    have h : I.support.compl = U := by
      ext x
      change x ∉ (I.support : Set (Spec (.of R))) ↔ x ∈ puncturedSpectrum R
      rw [sliceCenter_support rad]
      exact (mem_puncturedSpectrum_iff R x).symm
    rw [h]
  have dense : IsSchemeTheoreticallyDominant V.ι := by
    rw [← eq]
    exact I.isEffectiveCartier_comap_blowupToBase.isSchemeTheoreticallyDominant_support_compl_ι
  have noeth : IsNoetherian I.blowup :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian I.blowupToBase
      __ := QuasiCompact.compactSpace_of_compactSpace I.blowupToBase }
  have qc : QuasiCompact V.ι := inferInstance
  refine (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨?_, IsSchemeTheoreticallyDominant.isReduced V.ι⟩
  rw [irreducibleSpace_def, Set.top_eq_univ, ← V.ι.denseRange.closure_eq]
  have h := (IrreducibleSpace.isIrreducible_univ V.toScheme).image V.ι V.ι.continuous.continuousOn
  rw [Set.image_univ] at h
  exact h.closure

/-- The slice blowup is a finite type birational model over the local base. -/
theorem slice_blowup_dim (dim : ringKrullDim R = 2)
    (rad : J.radical = IsLocalRing.maximalIdeal R) :
    topologicalKrullDim (sliceCenter J).blowup = 2 := by
  have := slice_blowup_integral dim rad
  have := slice_blowup_iso rad
  have nonempty : Nonempty (puncturedSpectrum R) :=
    (nonempty_puncturedSpectrum_iff R).mpr (by rw [dim]; norm_num)
  obtain ⟨s, hs, sec⟩ := punctured_section (sliceCenter J).blowupToBase
  exact dim_of_open_section _ _ s sec dim

end Surfaces.Geonormal.Taylor
