/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryPair
public import Surfaces.Eff.IndependentParameters

/-! # Two cusps over the field of three independent parameters
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

noncomputable section

namespace Parameters

open Binary

variable (F : Type u) [Field F] {σ : Type u}
  (K : Type u) [Field K] [Algebra (MvPolynomial σ F) K] [IsFractionRing (MvPolynomial σ F) K]
  {i j l : σ}

@[expose] def marked (i j : σ) : Binary K := cusp (var F K j ^ 2 - var F K i ^ 3)

theorem param {a : K} (δ : Derivation ℤ K K) (h : δ a ≠ 0) :
    (cusp a).Parameters := by
  refine cusp_parameters ((δ a)⁻¹ • δ) ?_
  rw [smul_apply, smul_eq_mul, inv_mul_cancel₀ h]

/-- At least one partial derivative of t² − s³ is nonzero in every characteristic. -/
theorem marked_regular (h : i ≠ j) : (marked F K i j).Parameters := by
  by_cases two : (2 : K) = 0
  · have three : (3 : K) ≠ 0 := by
      rw [show (3 : K) = 2 + 1 by norm_num, two, zero_add]
      exact one_ne_zero
    apply param K (deriv F K i)
    simp [Derivation.leibniz_pow, deriv_other F K h, nsmul_eq_mul, three, ne]
  · apply param K (deriv F K j)
    simp [Derivation.leibniz_pow, deriv_other F K h.symm, nsmul_eq_mul, two, ne]

open MonoidalCategory

/-- The surface C × D over F(s,t,b), with a marked point on C. -/
theorem surface (h : i ≠ j) (hi : l ≠ i) (hj : l ≠ j) :
    SurfaceOver ((marked F K i j).obj ⊗ (cusp (var F K l)).obj) := by
  apply pair_cusp (marked_regular F K h) (deriv F K l) _ _ (deriv_same F K l)
  · exact Derivation.map_one_eq_zero _
  · change deriv F K l (var F K j ^ 2 - var F K i ^ 3) = 0
    simp [Derivation.leibniz_pow, deriv_other F K hi, deriv_other F K hj]

end Parameters

end

end Surfaces.Eff
