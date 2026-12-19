/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NegativeTest

/-! # A curve of negative canonical degree and nonpositive square

In a negative direction orthogonal to H, the Pell estimate gives an
effective divisor of bounded nonpositive square with positive H-degree.
At least one of its components has nonpositive intersection with it.
Applying this to the projection of K yields the surface alternative.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {H K D T : SchemeWeilDivisor X}

theorem nonpositive_component (h : RegularSurface k X) (ne : D ≠ 0) (eff : ∀ i, 0 ≤ D i)
    (sq : h.pairing D D ≤ 0) : ∃ i, h.entry i i ≤ 0 ∧ row h i D ≤ 0 := by
  obtain ⟨i, hi, e⟩ : ∃ i ∈ D.support, row h i D ≤ 0 := by
    by_contra! all
    rw [expand_left] at sq
    exact sq.not_gt (Finset.sum_pos (fun i hi ↦
      mul_pos ((eff i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm) (all i hi))
      (Finsupp.support_nonempty_iff.mpr ne))
  refine ⟨i, le_of_not_gt fun gt ↦ ?_, e⟩
  exact (mul_pos ((eff i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm) gt).not_ge
    ((row_lower h eff i).trans e)

namespace NegativeTest

variable (t : NegativeTest h K H) (th : h.SerreTheory K)

include t th

theorem negative_direction (orth : h.pairing T H = 0) (neg : h.pairing T T < 0)
    (down : h.pairing T K ≤ 0) : ∃ i, h.entry i i ≤ 0 ∧ row h i T < 0 := by
  let a := h.pairing H H
  let d := -(a * h.pairing T T)
  have pos : 0 < a := t.square
  have hd : 0 < d := neg_pos.mpr (mul_neg_of_pos_of_neg pos neg)
  obtain ⟨x, y, hx, hy, big, low, high⟩ := bounded_norm hd
    (a * d - 2 * chi k (1 : LineBundleClass X))
  let A := x • H + (y * a) • T
  have pair (B) : h.pairing A B = x * h.pairing H B + (y * a) * h.pairing T B := by
    simp only [A, map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  have ah : h.pairing A H = x * a := by rw [pair, orth, mul_zero, add_zero]
  have sq : h.pairing A A = a * (x ^ 2 - d * y ^ 2) := by
    rw [pair, h.pairing_comm H A, ah, h.pairing_comm T A, pair T, h.pairing_comm H T, orth]
    unfold d
    ring
  have ak : h.pairing A K ≤ -x := by
    rw [pair, h.pairing_comm H K]
    have up := mul_nonpos_of_nonneg_of_nonpos (mul_pos hy pos).le down
    have b := mul_le_mul_of_nonneg_left (show h.pairing K H ≤ -1 by
      have := t.negative
      omega) hx.le
    rw [mul_neg_one] at b
    omega
  have good : 0 < chi k (h.line A) := by
    have rr := h.riemannRoch th.bounds th.dual A
    rw [map_sub, sq] at rr
    have bound := mul_le_mul_of_nonneg_left low pos.le
    rw [mul_neg] at bound
    omega
  obtain ⟨E, eff, line⟩ := t.effective_of_chi th (ah.symm ▸ (mul_pos hx pos).le) good
  have ne : E ≠ 0 := by
    intro z
    have a' := h.pairing_congr line H
    rw [z, map_zero, LinearMap.zero_apply, ah] at a'
    exact (mul_pos hx pos).ne a'
  have bound : h.pairing E E ≤ 0 := by
    rw [h.pairing_congr line, h.pairing_comm, h.pairing_congr line, sq]
    exact mul_nonpos_of_nonneg_of_nonpos pos.le high
  obtain ⟨i, self, le⟩ := nonpositive_component h ne eff bound
  refine ⟨i, self, lt_of_not_ge fun ge ↦ ?_⟩
  rw [row, h.pairing_comm, h.pairing_congr line, pair, h.pairing_comm H,
    h.pairing_comm T] at le
  exact (add_pos_of_pos_of_nonneg (mul_pos hx (t.positive i))
    (mul_nonneg (mul_pos hy pos).le ge)).not_ge le

theorem alternative :
    PositivePrimes h ∨ ∃ i, h.entry i i ≤ 0 ∧ row h i K < 0 := by
  let a := h.pairing H H
  let b := -h.pairing K H
  let T := a • K + b • H
  have pair (D) : h.pairing T D = a * h.pairing K D + b * h.pairing H D := by
    simp only [T, map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  have orth : h.pairing T H = 0 := by rw [pair]; unfold a b; ring
  have sq := t.hodge th orth
  have pos : 0 < a := t.square
  have hb : 0 < b := neg_pos.mpr t.negative
  have down : h.pairing T K ≤ 0 := by
    rw [pair T, h.pairing_comm H T, orth, mul_zero, add_zero, h.pairing_comm] at sq
    exact nonpos_of_mul_nonpos_right sq pos
  have force (i) (le : row h i T ≤ 0) : row h i K < 0 := by
    rw [row, h.pairing_comm, pair, h.pairing_comm K, h.pairing_comm H] at le
    exact lt_of_not_ge fun ge ↦ (add_pos_of_nonneg_of_pos (mul_nonneg pos.le ge)
      (mul_pos hb (t.positive i))).not_ge le
  rcases sq.lt_or_eq with neg | zero
  · obtain ⟨i, le, lt⟩ := t.negative_direction th orth neg down
    exact .inr ⟨i, le, force i lt.le⟩
  by_cases all : PositivePrimes h
  · exact .inl all
  unfold PositivePrimes at all
  push Not at all
  obtain ⟨i, le⟩ := all
  exact .inr ⟨i, le, force i (by rw [row, h.pairing_comm, t.hodge_zero th orth zero])⟩

end NegativeTest

namespace NegativeTest

variable (t : NegativeTest h K H) (th : h.SerreTheory K) (all : PositivePrimes h)

include t th all

theorem null_of_positive (orth : h.pairing T H = 0) : h.pairing T T = 0 := by
  refine (t.hodge th orth).eq_or_lt.resolve_right fun neg ↦ ?_
  by_cases down : h.pairing T K ≤ 0
  · obtain ⟨i, le, -⟩ := t.negative_direction th orth neg down
    exact (all i).not_ge le
  have a : h.pairing (-T) H = 0 := by rw [map_neg, LinearMap.neg_apply, orth, neg_zero]
  have b : h.pairing (-T) (-T) < 0 := by
    rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    exact neg
  have c : h.pairing (-T) K ≤ 0 := by rw [map_neg, LinearMap.neg_apply]; omega
  obtain ⟨i, le, -⟩ := t.negative_direction th a b c
  exact (all i).not_ge le

theorem proportional (D E : SchemeWeilDivisor X) :
    h.pairing H H * h.pairing D E = h.pairing D H * h.pairing H E := by
  let T := h.pairing H H • D - h.pairing D H • H
  have eq (B) : h.pairing T B = h.pairing H H * h.pairing D B -
      h.pairing D H * h.pairing H B := by
    simp only [T, map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  have orth : h.pairing T H = 0 := by rw [eq, mul_comm, sub_self]
  have z := t.hodge_zero th orth (t.null_of_positive th all orth) E
  rwa [eq, sub_eq_zero] at z

theorem rank_one (A D E : SchemeWeilDivisor X) :
    h.pairing A A * h.pairing D E = h.pairing A D * h.pairing A E := by
  apply mul_left_cancel₀ t.square.ne'
  rw [← mul_assoc, t.proportional th all A A, ← mul_assoc, t.proportional th all A D,
    h.pairing_comm H A, h.pairing_comm H D]
  rw [show h.pairing A H * h.pairing A H * h.pairing D E =
    h.pairing A H * (h.pairing A H * h.pairing D E) by ring]
  have a := t.proportional th all A E
  have b := t.proportional th all D E
  apply mul_left_cancel₀ t.square.ne'
  linear_combination (h.pairing A H ^ 2) * b -
    (h.pairing A H * h.pairing D H) * a

theorem positive_anti (i) : 0 < row h i (-K) := by
  apply pos_of_mul_pos_right _ t.square.le
  rw [row, t.proportional th all, map_neg, h.pairing_comm H K]
  exact mul_pos (t.positive i) (neg_pos.mpr t.negative)

end NegativeTest

end Surfaces.Eff
