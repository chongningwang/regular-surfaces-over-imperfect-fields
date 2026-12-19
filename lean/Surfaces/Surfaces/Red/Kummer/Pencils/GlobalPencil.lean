/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Lines.LineResidue
public import TauCeti.RingTheory.Kaehler.FormallyEtale

/-! # Globally regular parameters for surface pencils -/

public section
noncomputable section

open Polynomial

namespace Surfaces.Red.Kummer

universe u

open KaehlerDifferential

variable (k A : Type u) [Field k] [PerfectField k] [CommRing A] [IsDomain A]
  [Algebra k A] [Algebra.FiniteType k A]

/-- Choose coordinates in the original ring whose differentials form a basis
at the generic point. Only the assertion of étaleness requires shrinking. -/
theorem global_coordinates :
    ∃ n : ℕ, ∃ _ : Algebra (MvPolynomial (Fin n) k) A,
      IsScalarTower k (MvPolynomial (Fin n) k) A ∧
      Algebra.IsEtaleAt (MvPolynomial (Fin n) k) (⊥ : Ideal A) := by
  let I : Ideal A := ⊥
  have : I.IsPrime := Ideal.isPrime_bot
  let L := Localization.AtPrime I
  have : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FormallySmooth k L := generic_smooth k A
  obtain ⟨ι, a, b, hb⟩ := Module.exists_basis_of_span_of_flat _
    (span_range_map_derivation_of_isLocalization k A L I.primeCompl)
  have : Finite ι := Module.Finite.finite_basis b
  let n := Nat.card ι
  let e : ι ≃ Fin n := Finite.equivFin ι
  let f := MvPolynomial.aeval (R := k) (a ∘ e.symm)
  let := f.toRingHom.toAlgebra
  have tower : IsScalarTower k (MvPolynomial (Fin n) k) A :=
    .of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have : IsScalarTower k (MvPolynomial (Fin n) k) L :=
    IsScalarTower.to₁₂₄ k (MvPolynomial (Fin n) k) A L
  refine ⟨n, inferInstance, tower, ?_⟩
  change Algebra.FormallyEtale (MvPolynomial (Fin n) k) L
  apply TauCeti.formallyEtale_of_bijective_mapBaseChange (R := k)
  apply TauCeti.bijective_mapBaseChange_of_basis (mvPolynomialBasis k (Fin n)) (b.reindex e)
  intro i
  rw [mvPolynomialBasis_apply, map_D, Module.Basis.reindex_apply, hb,
    Function.comp_apply, map_D, IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) k) A L]
  simp [RingHom.algebraMap_toAlgebra, f]

theorem global_plane_chart (dim : ringKrullDim A = 2) :
    ∃ _ : Algebra (Plane k) A, IsScalarTower k (Plane k) A ∧
      ∃ d : A, d ≠ 0 ∧ Algebra.IsStandardEtale (Plane k) (Localization.Away d) := by
  obtain ⟨n, alg, tow, et⟩ := global_coordinates k A
  have : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FinitePresentation (MvPolynomial (Fin n) k) A :=
    .of_restrict_scalars_finitePresentation k _ _
  obtain ⟨d, hd, std⟩ := Algebra.IsEtaleAt.exists_isStandardEtale
    (R := MvPolynomial (Fin n) k) (⊥ : Ideal A)
  have nz : d ≠ 0 := hd
  have := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
  have : Algebra.FinitePresentation A (Localization.Away d) :=
    IsLocalization.Away.finitePresentation d
  have : Algebra.FiniteType k (Localization.Away d) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : IsScalarTower k (MvPolynomial (Fin n) k) (Localization.Away d) :=
    IsScalarTower.to₁₂₄ k _ A _
  have eq := dimension_etale k (Localization.Away d) n
  rw [TauCeti.ringKrullDim_localization_away k nz, dim] at eq
  have hn : 2 = n := by exact_mod_cast eq
  subst n
  exact ⟨alg, tow, d, nz, std⟩

/-- The pencil can be taken to be a regular function on the original affine
surface. Its choice does not require the surface to be regular. -/
theorem global_pencil (K R : Type u) [Field K] [IsAlgClosed K] [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra.FiniteType K R] (dim : ringKrullDim R = 2) :
    ∃ t : R, GoodPencil K t := by
  obtain ⟨alg, tow, d, hd, et⟩ := global_plane_chart K R dim
  let B := Localization.Away d
  have : IsDomain B := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have : IsScalarTower K (Plane K) B := IsScalarTower.to₁₂₄ K _ R _
  obtain ⟨z, hz⟩ := (parallel_lines K).direction B
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  refine ⟨algebraMap (Plane K) R z, GoodPencil.of_away B hd ?_⟩
  rwa [← IsScalarTower.algebraMap_apply (Plane K) R B]

/-- The pencil hypothesis of generic restriction. -/
theorem surface_pencils (K : Type u) [Field K] [IsAlgClosed K] : SurfacePencils K := by
  intro R _ _ _ _ _ dim
  exact global_pencil K R dim

end Surfaces.Red.Kummer
