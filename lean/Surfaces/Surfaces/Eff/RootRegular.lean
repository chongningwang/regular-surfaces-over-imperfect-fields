/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryGenus
public import TauCeti.RingTheory.RegularLocalRing.Hypersurface
public import Mathlib.RingTheory.Derivation.MapCoeffs

/-! # Regularity by differentiating a coefficient
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial

noncomputable section

namespace RootAlgebra

variable {R : Type u} [CommRing R]

/-- Extend an absolute derivation by fixing the indeterminate. -/
@[expose] def coeffDer (δ : Derivation ℤ R R) : Derivation ℤ R[X] R[X] :=
  let _ : Differential R := ⟨δ⟩
  Differential.mapCoeffs

@[simp] theorem coeffDer_C (δ : Derivation ℤ R R) (a : R) :
    coeffDer δ (C a) = C (δ a) := by
  let _ : Differential R := ⟨δ⟩
  exact Differential.mapCoeffs_C a

@[simp] theorem coeffDer_X (δ : Derivation ℤ R R) :
    coeffDer δ X = 0 := by
  let _ : Differential R := ⟨δ⟩
  exact Differential.mapCoeffs_X

@[simp] theorem coeffDer_pow (δ : Derivation ℤ R R) (n : ℕ) :
    coeffDer δ (X ^ n) = 0 := by
  rw [Derivation.leibniz_pow, coeffDer_X, smul_zero, smul_zero]

@[simp] theorem coeffDer_eq (δ : Derivation ℤ R R) (n : ℕ) (h : R) :
    coeffDer δ (X ^ n - C h) = -C (δ h) := by
  rw [map_sub, coeffDer_pow, zero_sub, coeffDer_C]

/-- This works equally well when the exponent vanishes in the base ring. -/
theorem regular [IsRegularRing R] (n : ℕ) {h : R} (δ : Derivation ℤ R R)
    (eq : δ h = 1) : IsRegularRing (RootAlgebra n h) := by
  let f := X ^ n - C h
  change IsRegularRing (R[X] ⧸ Ideal.span {f})
  refine isRegularRing_iff.mpr fun P _ ↦ ?_
  apply Ideal.isRegularLocalRing_localization_of_derivation_notMem (f := f) P (D := coeffDer δ)
  rw [coeffDer_eq δ n h, eq, map_one, Ideal.neg_mem_iff]
  exact Ideal.one_notMem _

end RootAlgebra

end

end Surfaces.Eff
