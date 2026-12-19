/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.IndependentParameters

/-! # Regularity for the coefficients of the diagonal plane cubic
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Derivation

noncomputable section

namespace Binary

variable {k : Type u} [Field k]

/-- Normalize the equation s x³ + t y³ + 1 = 0 on the finite chart. -/
@[expose] def diagonalPlane (s t : k) := plane (-s / t) (-1 / t)

theorem diagonalPlane_parameters {s t : k} (ht : t ≠ 0)
    (d e : Derivation ℤ k k) (ds : d s = 1) (dt : d t = 0) (es : e s = 0) (et : e t = 1) :
    (diagonalPlane s t).Parameters := by
  let f : Derivation ℤ k k := -t • d
  let g : Derivation ℤ k k := (s * t) • d + (t ^ 2) • e
  have ax (δ : Derivation ℤ k k) :
      (-s / t) * δ t + t * δ (-s / t) = -δ s := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← Derivation.leibniz, div_mul_cancel₀ _ ht, map_neg]
  have bx (δ : Derivation ℤ k k) :
      (-1 / t) * δ t + t * δ (-1 / t) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← Derivation.leibniz, div_mul_cancel₀ _ ht, map_neg,
      Derivation.map_one_eq_zero, neg_zero]
  have h : (-s / t) * t ^ 2 = -(s * t) := by
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ ht, neg_mul]
  have j : (-1 / t) * t ^ 2 = -t := by
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ ht, neg_one_mul]
  refine diagonal (D := plane (-s / t) (-1 / t)) rfl f g ?_ ?_ ?_ ?_ <;>
    apply mul_left_cancel₀ ht
  · have u := ax f
    simp only [f, smul_apply, smul_eq_mul, dt, mul_zero, zero_add, ds, mul_one, neg_neg] at u
    exact u.trans (mul_one _).symm
  · have u := bx f
    simp only [f, smul_apply, smul_eq_mul, dt, mul_zero, zero_add] at u
    exact u.trans (mul_zero _).symm
  · have u := ax g
    simp only [g, add_apply, smul_apply, smul_eq_mul, dt, mul_zero, zero_add, et, mul_one,
      h, ds, es, add_zero] at u
    exact (add_left_cancel (u.trans (add_zero _).symm)).trans (mul_zero _).symm
  · have u := bx g
    simp only [g, add_apply, smul_apply, smul_eq_mul, dt, mul_zero, zero_add, et, mul_one,
      j, neg_add_eq_zero] at u
    simpa only [diagonalPlane, plane, mul_one, eq_comm, g, add_apply,
      smul_apply, smul_eq_mul] using u

end Binary

end

end Surfaces.Eff
