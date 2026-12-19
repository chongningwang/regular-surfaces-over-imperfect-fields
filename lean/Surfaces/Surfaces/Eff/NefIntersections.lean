/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Irregularity
public import Surfaces.Eff.PullMultiples

/-! # Numerical tests for nef classes on a ruled surface

The test divisor for the index inequality comes by adding whole fibers
to a positive divisor. For a nef class of negative square, reflection of
the test divisor would give a big class negative on the nef class.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K T H D E : SchemeWeilDivisor X}

theorem NegativeRuling.test (r : NegativeRuling k X K) (h : RegularSurface k X) :
    ∃ T, NegativeTest h K T := by
  obtain ⟨U, eff, -, pos⟩ := h.positive_section
  obtain ⟨F, M, rep, f⟩ := r.full h
  let n : ℕ := (h.pairing K U).natAbs + 1
  refine ⟨U + n • F, fun i ↦ add_nonneg (eff i) (scaled_effective f.effective n i), ?_, ?_⟩
  · intro i
    have nn : 0 ≤ row h i F := by
      rw [row, f.projection, fiberDegree_prime]
      exact mul_nonneg (Int.natCast_nonneg _) f.positive.le
    rw [map_add, map_nsmul]
    exact add_pos_of_pos_of_nonneg (pos i) (smul_nonneg (Nat.zero_le _) nn)
  rw [map_add, map_nsmul, nsmul_eq_mul, f.projection]
  have neg := mul_neg_of_neg_of_pos r.negative f.positive
  have := mul_le_mul_of_nonneg_left (show fiberDegree r.g K * eulerDegree k M ≤ -1 by omega)
    (Int.natCast_nonneg n)
  unfold n at *
  omega

namespace NegativeTest

variable (t : NegativeTest h K T) (th : h.SerreTheory K)

include t th

theorem nef_positive (nef : ∀ i, 0 ≤ row h i H) (ne : h.pairing H ≠ 0) :
    0 < h.pairing H T := by
  rw [h.pairing_comm]
  have nn := pair_nonneg h t.effective nef
  apply nn.lt_of_ne
  intro z
  apply ne
  rw [pairing_zero_iff, numTrivial_rows]
  intro i
  obtain ⟨n, D, eff, eq⟩ := (t.twisted_effective th t.square t.square (primeDiv i)).exists
  have nonneg := pair_nonneg h eff nef
  rw [h.pairing_congr eq, map_sub, LinearMap.sub_apply, map_nsmul, LinearMap.smul_apply,
    ← z, smul_zero, zero_sub, neg_nonneg] at nonneg
  exact le_antisymm nonneg (nef i)

theorem big_nef_pair (big : 0 < h.pairing D D) (pos : 0 < h.pairing D T)
    (nef : ∀ i, 0 ≤ row h i H) (ne : h.pairing H ≠ 0) : 0 < h.pairing D H := by
  have nt := t.nef_positive th nef ne
  obtain ⟨n, E, eff, eq⟩ := (t.twisted_effective th big pos T).exists
  have nn := pair_nonneg h eff nef
  rw [h.pairing_congr eq, map_sub, LinearMap.sub_apply, map_nsmul, LinearMap.smul_apply,
    nsmul_eq_mul, sub_nonneg, h.pairing_comm T H] at nn
  exact pos_of_mul_pos_right (nt.trans_le nn) (Int.natCast_nonneg _)

theorem nef_square (nef : ∀ i, 0 ≤ row h i H) : 0 ≤ h.pairing H H := by
  by_contra! low
  have nz : h.pairing H ≠ 0 := fun e ↦ by rw [e, LinearMap.zero_apply] at low; omega
  have pos := t.nef_positive th nef nz
  let B := (2 * h.pairing H T) • H - h.pairing H H • T
  have eq (D) : h.pairing B D = (2 * h.pairing H T) * h.pairing H D -
      h.pairing H H * h.pairing T D := by
    simp only [B, map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  have high : h.pairing B B = (h.pairing H H)^2 * h.pairing T T := by
    rw [eq, h.pairing_comm H B, h.pairing_comm T B, eq H, eq T, h.pairing_comm T H]
    ring
  have big : 0 < h.pairing B B := by rw [high]; exact mul_pos (sq_pos_of_ne_zero low.ne) t.square
  have orient : 0 < h.pairing B T := by
    rw [eq]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos low t.square).trans
      (mul_pos (mul_pos (by decide) pos) pos))
  have b := t.big_nef_pair th big orient nef nz
  rw [eq, h.pairing_comm T H] at b
  linarith [mul_neg_of_pos_of_neg pos low]

end NegativeTest


/-- A positive part of a nef divisor meets a nonzero effective remainder. -/
theorem NegativeTest.meeting (t : NegativeTest h K T) (th : h.SerreTheory K)
    (eff : ∀ i, 0 ≤ D i) (ne : D ≠ 0) (nef : ∀ i, 0 ≤ row h i (H + D))
    (pos : 0 < h.pairing H T) (high : 0 < h.pairing H (H + D)) :
    ∃ i ∈ D.support, 0 < row h i H := by
  by_contra! no
  have low : h.pairing D H ≤ 0 := by
    rw [expand_left]
    exact Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (eff i) (no i hi)
  have nn := pair_nonneg h eff nef
  rw [map_add] at nn
  rw [map_add, h.pairing_comm H D] at high
  have d := pair_pos h eff ne t.positive
  let U := h.pairing D T • H - h.pairing H T • D
  have eq (B) : h.pairing U B = h.pairing D T * h.pairing H B -
      h.pairing H T * h.pairing D B := by
    simp only [U, map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  have bad := t.hodge th (D := U) (by rw [eq, mul_comm, sub_self])
  rw [eq, h.pairing_comm H U, h.pairing_comm D U, eq H, eq D, h.pairing_comm H D] at bad
  exact bad.not_gt (sub_pos.mpr (lt_of_le_of_lt
    (mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos d.le low).trans (mul_nonneg pos.le (by omega)))))
    (mul_pos d (sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos pos.le low).trans_lt
      (mul_pos d (by omega)))))))

end Surfaces.Eff
