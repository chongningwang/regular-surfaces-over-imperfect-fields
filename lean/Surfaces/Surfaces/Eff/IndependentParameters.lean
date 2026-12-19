/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryDual
public import TauCeti.RingTheory.Derivation.Localization
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Independent coefficients over a rational function field
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MvPolynomial
open scoped nonZeroDivisors

noncomputable section

namespace Parameters

variable (F : Type u) [Field F] {σ : Type u}

abbrev FieldOf (σ : Type u) := FractionRing (MvPolynomial σ F)

variable (K : Type u) [Field K] [Algebra (MvPolynomial σ F) K] [IsFractionRing (MvPolynomial σ F) K]

@[expose] def var (i : σ) : K := algebraMap (MvPolynomial σ F) _ (X i)

theorem ne (i : σ) : var F K i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial σ F) K)).mpr (X_ne_zero i)

@[expose] def deriv (i : σ) : Derivation ℤ K K :=
  let A := MvPolynomial σ F
  let δ := (Algebra.linearMap A K).compDer
    ((pderiv i : Derivation F A A).restrictScalars ℤ)
  δ.extendOfIsLocalization A⁰

@[simp] theorem deriv_same (i : σ) : deriv F K i (var F K i) = 1 := by
  unfold deriv var
  rw [Derivation.extendOfIsLocalization_algebraMap]
  change algebraMap (MvPolynomial σ F) K (pderiv i (X i)) = _
  rw [pderiv_X_self, map_one]

theorem deriv_other {i j : σ} (h : i ≠ j) : deriv F K i (var F K j) = 0 := by
  unfold deriv var
  rw [Derivation.extendOfIsLocalization_algebraMap]
  change algebraMap (MvPolynomial σ F) K (pderiv i (X j)) = _
  rw [pderiv_X_of_ne h.symm, map_zero]

open Binary

theorem quartic_regular {i j : σ} (h : i ≠ j) :
    (quartic (var F K i) (var F K j)).Parameters :=
  Binary.diagonal rfl (deriv F K i) (deriv F K j) (deriv_same F K i) (deriv_other F K h)
    (deriv_other F K h.symm) (deriv_same F K j)

theorem plane_regular {i j : σ} (h : i ≠ j) :
    (plane (var F K i) (var F K j)).Parameters :=
  Binary.diagonal rfl (deriv F K i) (deriv F K j) (deriv_same F K i) (deriv_other F K h)
    (deriv_other F K h.symm) (deriv_same F K j)

theorem cusp_regular (i : σ) : (cusp (var F K i)).Parameters :=
  cusp_parameters (deriv F K i) (deriv_same F K i)

end Parameters

end

end Surfaces.Eff
