/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SurfaceProgram

/-! # Starting the surface program when the anticanonical class is nef

A prime of strictly negative canonical degree and sufficiently many
copies of a positive effective divisor give the required test.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {K : SchemeWeilDivisor X} {A : Model k}

theorem negative_test_of_nef (h : RegularSurface k X)
    (nef : ∀ i, 0 ≤ row h i (-K)) (nonzero : ¬ NumTrivial k X (h.line K)) :
    ∃ T, NegativeTest h K T := by
  have le (i) : row h i K ≤ 0 := neg_nonneg.mp (by rw [← map_neg]; exact nef i)
  rw [numTrivial_rows] at nonzero
  push Not at nonzero
  obtain ⟨i, ne⟩ := nonzero
  have low := (le i).lt_of_ne ne
  obtain ⟨H, eff, -, pos⟩ := h.positive_section
  let n := (h.entry i i).natAbs + 1
  have pn : (0 : ℤ) < n := by positivity
  have pe : 0 ≤ primeDiv i := Finsupp.single_nonneg.mpr zero_le_one
  refine ⟨n • H + primeDiv i, fun j ↦ add_nonneg (scaled_effective eff _ j) (pe j), ?_, ?_⟩
  · intro j
    rw [map_add, map_nsmul, nsmul_eq_mul, row_prime]
    by_cases eq : j = i
    · subst j
      have := le_mul_of_one_le_right pn.le (show 1 ≤ row h i H from pos i)
      unfold n at *
      omega
    exact add_pos_of_pos_of_nonneg (mul_pos pn (pos j)) (h.entry_facts eq).2
  have nn := pair_nonneg h eff nef
  rw [map_neg, neg_nonneg] at nn
  rw [map_add, map_nsmul, nsmul_eq_mul, h.pairing_comm K H, h.pairing_comm K (primeDiv i)]
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos pn.le nn) low

end Surfaces.Eff
