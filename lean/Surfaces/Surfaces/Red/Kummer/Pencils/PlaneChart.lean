/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Pencils.PencilOpen
public import TauCeti.RingTheory.Smooth.KrullDimension
public import Mathlib.RingTheory.Unramified.LocalStructure

/-! # A standard étale plane chart on a surface -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace Surfaces.Red.Kummer

universe u

variable (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A]
  [Algebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- Work at the generic point so that no regularity hypothesis on the model is needed. -/
theorem generic_smooth : Algebra.IsSmoothAt k (⊥ : Ideal A) := by
  let L := Localization.AtPrime (⊥ : Ideal A)
  have : IsFractionRing A L := by
    have eq : nonZeroDivisors A = (⊥ : Ideal A).primeCompl := by
      ext a
      exact mem_nonZeroDivisors_iff_ne_zero
    change IsLocalization (nonZeroDivisors A) L
    rw [eq]
    infer_instance
  let : Field L := IsFractionRing.toField A
  exact Algebra.FormallySmooth.of_perfectField (K := k) (L := L)

omit [PerfectField k] in
theorem dimension_etale (n : ℕ) [Algebra (MvPolynomial (Fin n) k) A]
    [IsScalarTower k (MvPolynomial (Fin n) k) A] [Algebra.Etale (MvPolynomial (Fin n) k) A] :
    ringKrullDim A = n := by
  let P := MvPolynomial (Fin n) k
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  have := m.isMaximal_under_of_finiteType k (A := P)
  rw [← TauCeti.height_eq_ringKrullDim_of_isMaximal k m,
    Ideal.height_eq_height_under_of_quasiFinite (R := P) m,
    MvPolynomial.height_eq_natCard_of_isMaximal (m.under P), Nat.card_fin]
  norm_cast

abbrev Plane (K : Type u) [Field K] := MvPolynomial (Fin 2) K

/-- After one principal localization the surface admits a single monic equation
over the affine plane with an auxiliary element inverted. -/
theorem plane_chart (dim : ringKrullDim A = 2) :
    ∃ d : A, d ≠ 0 ∧ ∃ _ : Algebra (Plane k) (Localization.Away d),
      IsScalarTower k (Plane k) (Localization.Away d) ∧
      Algebra.IsStandardEtale (Plane k) (Localization.Away d) := by
  have : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have := generic_smooth k A
  obtain ⟨d, hd, n, alg, tow, et⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := (⊥ : Ideal A))
  have nz : d ≠ 0 := hd
  have := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
  have : Algebra.FinitePresentation A (Localization.Away d) :=
    IsLocalization.Away.finitePresentation d
  have : Algebra.FiniteType k (Localization.Away d) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have eq := dimension_etale k (Localization.Away d) n
  rw [TauCeti.ringKrullDim_localization_away k nz, dim] at eq
  have hn : 2 = n := by exact_mod_cast eq
  subst n
  exact ⟨d, nz, alg, tow, et⟩

end Surfaces.Red.Kummer
