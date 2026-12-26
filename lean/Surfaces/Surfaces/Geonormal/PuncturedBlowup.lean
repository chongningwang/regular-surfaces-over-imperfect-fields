/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.BlowupPrincipalization
public import Surfaces.Geonormal.BirationalDimension
public import Surfaces.Geonormal.PuncturedCotangent
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
public import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import all Surfaces.Geonormal.BlowupPrincipalization

/-! # The slice blowup over the punctured local surface -/

public section
noncomputable section
namespace Surfaces.Geonormal.Taylor

open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry Scheme.Modules TauCeti.IsLocalRing

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] {J : Ideal R}

/-- The support of a primary slice center is exactly the closed point. -/
theorem sliceCenter_support (rad : J.radical = IsLocalRing.maximalIdeal R) :
    ((sliceCenter J).support : Set (Spec (.of R))) = {IsLocalRing.closedPoint R} := by
  rw [sliceCenter, coe_support_ofIdealTop, Spec_zeroLocus, ← Ideal.coe_comap,
    Ideal.comap_map_of_bijective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)]
  exact zeroLocus_eq_singleton_closedPoint (by rwa [Ideal.span_eq])

/-- The blowup changes nothing over the punctured local scheme. -/
theorem slice_blowup_iso (rad : J.radical = IsLocalRing.maximalIdeal R) :
    IsIso ((sliceCenter J).blowupToBase ∣_ puncturedSpectrum R) := by
  apply isIso_blowupToBase_restrict_of_disjoint_support
  rw [sliceCenter_support rad]
  exact Set.disjoint_left.mpr fun x hx eq ↦ (mem_puncturedSpectrum_iff R x).mp hx eq

variable {W : Scheme.{u}}

/-- The inverse of the restriction is an open section on the puncture. -/
theorem punctured_section (p : W ⟶ Spec (.of R)) [IsIso (p ∣_ puncturedSpectrum R)] :
    ∃ s : (puncturedSpectrum R).toScheme ⟶ W, IsOpenImmersion s ∧
      s ≫ p = (puncturedSpectrum R).ι := by
  let U := puncturedSpectrum R
  refine ⟨inv (p ∣_ U) ≫ (p ⁻¹ᵁ U).ι, inferInstance, ?_⟩
  rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]

/-- Restriction over the puncture commutes with passage to the blowup model. -/
theorem slice_composite_iso (rad : J.radical = IsLocalRing.maximalIdeal R)
    (q : W ⟶ (sliceCenter J).blowup)
    [hq : IsIso (q ∣_ (sliceCenter J).blowupToBase ⁻¹ᵁ puncturedSpectrum R)] :
    IsIso ((q ≫ (sliceCenter J).blowupToBase) ∣_ puncturedSpectrum R) := by
  rw [morphismRestrict_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hq (slice_blowup_iso rad)

/-- An integral model which preserves the open part over the puncture has a dense
section there. -/
theorem dense_section_of_slice_blowup [IsIntegral W] (dim : ringKrullDim R = 2)
    (rad : J.radical = IsLocalRing.maximalIdeal R) (q : W ⟶ (sliceCenter J).blowup)
    [hq : IsIso (q ∣_ (sliceCenter J).blowupToBase ⁻¹ᵁ puncturedSpectrum R)] :
    ∃ s : (puncturedSpectrum R).toScheme ⟶ W, IsDominant s ∧
      s ≫ (q ≫ (sliceCenter J).blowupToBase) = (puncturedSpectrum R).ι := by
  have iso := slice_composite_iso rad q
  have nonempty : Nonempty (puncturedSpectrum R) :=
    (nonempty_puncturedSpectrum_iff R).mpr (by rw [dim]; norm_num)
  obtain ⟨s, hs, sec⟩ := punctured_section (q ≫ (sliceCenter J).blowupToBase)
  exact ⟨s, inferInstance, sec⟩

variable [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R]

/-- A normal local surface is regular off the closed point. -/
theorem punctured_regular (dim : ringKrullDim R = 2) :
    IsRegular (puncturedSpectrum R).toScheme := by
  refine ⟨fun x ↦ ?_⟩
  apply (isRegularLocalRing_stalk_iff_of_isOpenImmersion (puncturedSpectrum R).ι x).mp
  let y : PrimeSpectrum R := x.val
  have hp := y.isPrime
  have ne : y.asIdeal ≠ IsLocalRing.maximalIdeal R := by
    intro eq
    exact (mem_puncturedSpectrum_iff R y).mp x.prop (PrimeSpectrum.ext eq)
  have small := punctured_height_le_one dim ne
  have pid := IsLocalization.AtPrime.isPrincipalIdealRing_of_height_le_one small
    (Localization.AtPrime y.asIdeal)
  exact (isRegularLocalRing_stalk_Spec_iff (.of R) y).mpr inferInstance

/-- The open part of the blowup over the puncture is regular. -/
theorem slice_blowup_regular (dim : ringKrullDim R = 2)
    (rad : J.radical = IsLocalRing.maximalIdeal R) :
    IsRegular ((sliceCenter J).blowupToBase ⁻¹ᵁ puncturedSpectrum R).toScheme := by
  have := punctured_regular dim
  have := slice_blowup_iso rad
  exact IsRegular.of_isOpenImmersion ((sliceCenter J).blowupToBase ∣_ puncturedSpectrum R)

/-- A proper regular resolution of the blowup preserving every regular open. -/
structure SliceResolution {R : Type u} [CommRing R] (J : Ideal R) where
  W : Scheme.{u}
  integral : IsIntegral W
  regular : IsRegular W
  q : W ⟶ (sliceCenter J).blowup
  proper : IsProper q
  preserves : ∀ U : (sliceCenter J).blowup.Opens, IsRegular U.toScheme → IsIso (q ∣_ U)

variable {K : Type u} [Field K] [Algebra K R] {g : ℕ}

/-- The scalar action on cohomology is induced by the map to the local base. -/
abbrev SliceResolution.overField (M : SliceResolution J) (K : Type u) [Field K] [Algebra K R] :
    M.W.Over (Spec (.of K)) :=
  ⟨(M.q ≫ (sliceCenter J).blowupToBase) ≫ Spec.map (CommRingCat.ofHom (algebraMap K R))⟩

/-- The numerical input is separate from the existence of a resolution. -/
def SliceResolution.HasGenus (M : SliceResolution J) (K : Type u) [Field K] [Algebra K R]
    (g : ℕ) : Prop :=
  let _ := M.overField K
  Module.Finite K (Cohomology (unit M.W) 1) ∧ Module.finrank K (Cohomology (unit M.W) 1) = g

/-- The open section over the puncture makes the proper composite birational,
so the resolution has dimension two. -/
theorem SliceResolution.dim (M : SliceResolution J) (dim : ringKrullDim R = 2)
    (rad : J.radical = IsLocalRing.maximalIdeal R) : topologicalKrullDim M.W = 2 := by
  have := M.integral
  have := M.proper
  have nonempty : Nonempty (puncturedSpectrum R) :=
    (nonempty_puncturedSpectrum_iff R).mpr (by rw [dim]; norm_num)
  have := M.preserves _ (slice_blowup_regular dim rad)
  have := slice_composite_iso rad M.q
  obtain ⟨s, hs, sec⟩ := punctured_section (M.q ≫ (sliceCenter J).blowupToBase)
  exact dim_of_open_section _ _ s sec dim

/-- The resolution supplies a blowup model without an independent choice of section. -/
theorem SliceResolution.model (M : SliceResolution J) (dim : ringKrullDim R = 2)
    (rad : J.radical = IsLocalRing.maximalIdeal R) (genus : M.HasGenus K g) :
    Nonempty (BlowupModel K J g) := by
  have := M.integral
  have := M.regular
  have iso := M.preserves _ (slice_blowup_regular dim rad)
  obtain ⟨s, hs, sec⟩ := dense_section_of_slice_blowup dim rad M.q
  exact ⟨⟨M.W, M.overField K, M.integral, inferInstance, (M.dim dim rad).le, M.q, M.proper, rfl,
    s, hs, sec, genus.1, genus.2⟩⟩

/-- Resolutions and their first cohomology for the primary slices in Theorem 8.3. -/
def SurfaceSliceResolutions (K R : Type u) [Field K] [CommRing R] [Algebra K R]
    [IsLocalRing R] (c n g : ℕ) : Prop :=
  ∀ S : Slice K R (Fin (c + 1)) n, S.J.radical = IsLocalRing.maximalIdeal R →
    ∃ M : SliceResolution S.J, M.HasGenus K g

theorem SurfaceSliceResolutions.models {c n : ℕ}
    (resolve : SurfaceSliceResolutions K R c n g) (dim : ringKrullDim R = 2) :
    SurfaceBlowupModels K R c n g := by
  intro S rad
  obtain ⟨M, h⟩ := resolve S rad
  exact M.model dim rad h

end Surfaces.Geonormal.Taylor
