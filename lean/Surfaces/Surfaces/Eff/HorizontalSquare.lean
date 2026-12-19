/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NefIntersections
public import Surfaces.Eff.MovingSection

/-! # Self-intersection of a horizontal boundary curve

Suppose that the horizontal curves have nonnegative square and genus at
least one over their constants. If a horizontal component C of a numerical
anticanonical divisor had positive square, the isotropic divisor
2(C·F)C − C²F would be nef and strictly positive on every horizontal
curve by the index inequality. Riemann–Roch then produces a horizontal
effective multiple, contrary to the vanishing of the square. The argument
works equally for sections and multisections.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X B : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K H T F D Δ : SchemeWeilDivisor X} {d : ℤ}
  {i j : CodimensionOnePoint X}

theorem NegativeTest.isotropic_effective (t : NegativeTest h K H) (th : h.SerreTheory K)
    (nef : ∀ j, 0 ≤ row h j T) (sq : h.pairing T T = 0) (neg : h.pairing K T < 0) :
    ∃ (n : ℤ) (E : SchemeWeilDivisor X), 0 < n ∧ (∀ j, 0 ≤ E j) ∧ h.line E = h.line (n • T) := by
  let n : ℤ := (2 * chi k (1 : LineBundleClass X)).natAbs + 1
  have pos : 0 < n := by unfold n; omega
  have good : 0 < chi k (h.line (n • T)) := by
    have rr := h.riemannRoch th.bounds th.dual (n • T)
    rw [map_zsmul h.pairing, LinearMap.smul_apply, smul_eq_mul, map_sub, map_zsmul, sq,
      smul_zero, zero_sub, h.pairing_comm T K] at rr
    have lo := le_mul_of_one_le_right pos.le (show 1 ≤ -h.pairing K T by omega)
    unfold n at *
    omega
  have nn : 0 ≤ h.pairing (n • T) H := by
    rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, h.pairing_comm]
    exact mul_nonneg pos.le (pair_nonneg h t.effective nef)
  obtain ⟨E, eff, line⟩ := t.effective_of_chi th nn good
  exact ⟨n, E, pos, eff, line⟩

theorem positive_component (eff : ∀ j, 0 ≤ D j) (nef : ∀ j, 0 ≤ row h j T)
    (coeff : 0 < D i) (meet : 0 < row h i T) : 0 < h.pairing D T := by
  rw [expand_left]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (eff j) (nef j))
    ⟨i, Finsupp.mem_support_iff.mpr coeff.ne', mul_pos coeff meet⟩

namespace FullFiber

variable [IsIntegral B] {g : X ⟶ B} (f : FullFiber h g F d)

include f

theorem meeting (pos : 0 < horizontalDegree (onPrime g i)) : 0 < row h i F := by
  rw [f.row_formula]
  exact mul_pos (Int.natCast_pos.mpr pos) f.positive

theorem horizontal_effective (t : NegativeTest h K H) (th : h.SerreTheory K)
    (nef : ∀ j, 0 ≤ row h j T) (sq : h.pairing T T = 0) (neg : h.pairing K T < 0)
    (meet : 0 < h.pairing T F) :
    ∃ j, 0 < horizontalDegree (onPrime g j) ∧ row h j T = 0 := by
  obtain ⟨n, E, pos, eff, rep⟩ := t.isotropic_effective th nef sq neg
  have high : 0 < h.pairing E F := by
    rw [h.pairing_congr rep, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_pos pos meet
  rw [f.projection] at high
  obtain ⟨j, m, coeff, pm, hd, -⟩ :=
    horizontal_prime g eff (pos_of_mul_pos_left high f.positive.le)
  refine ⟨j, hd, le_antisymm (le_of_not_gt fun a ↦ ?_) (nef j)⟩
  have lt := positive_component eff nef (i := j) (by rw [coeff]; exact Int.natCast_pos.mpr pm) a
  rw [h.pairing_congr rep, map_zsmul, LinearMap.smul_apply, smul_eq_mul, sq, mul_zero] at lt
  exact lt_irrefl _ lt

theorem index_bound (t : NegativeTest h K H) (th : h.SerreTheory K)
    (neg : fiberDegree g K < 0) (C J : SchemeWeilDivisor X) :
    h.pairing C F ^ 2 * h.pairing J J ≤ h.pairing J F *
      (2 * h.pairing C F * h.pairing J C - h.pairing C C * h.pairing J F) := by
  let V := h.pairing J F • C - h.pairing C F • J
  have vert : fiberDegree g V = 0 := by
    apply (mul_eq_zero.mp (show fiberDegree g V * d = 0 from ?_)).resolve_right f.positive.ne'
    rw [← f.projection]
    simp only [V, map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have le := f.nonpositive t th neg vert
  simp only [V, map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
    h.pairing_comm C J] at le
  linear_combination le

end FullFiber

theorem NegativeRuling.horizontal_square (r : NegativeRuling k X K) (th : h.SerreTheory K)
    (eff : ∀ j, 0 ≤ Δ j) (num : NumTrivial k X (h.line (K + Δ)))
    (gen : ∀ j, 0 < horizontalDegree (onPrime r.g j) → weight k j ≤ (curveGenus k j : ℤ))
    (nn : ∀ j, 0 < horizontalDegree (onPrime r.g j) → 0 < Δ j → 0 ≤ h.entry j j)
    (hd : 0 < horizontalDegree (onPrime r.g i)) (coeff : 0 < Δ i) : h.entry i i = 0 := by
  apply le_antisymm _ (nn i hd coeff)
  by_contra! big
  obtain ⟨H, t⟩ := r.test h
  obtain ⟨F, M, -, f⟩ := r.full h
  let u := row h i F
  let q := h.entry i i
  let T := (2 * u) • primeDiv i - q • F
  have up : 0 < u := f.meeting hd
  have ff : h.pairing F F = 0 := by rw [f.projection, f.vertical, zero_mul]
  have tf : 0 < h.pairing T F := by
    simp only [T, map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply,
      smul_eq_mul, ff, mul_zero, sub_zero]
    exact mul_pos (mul_pos (by decide) up) up
  have formula (j) : row h j T = 2 * u * row h j (primeDiv i) - q * row h j F := by
    simp only [T, map_sub, map_zsmul, smul_eq_mul]
  have sq : h.pairing T T = 0 := by
    have ii : h.pairing (primeDiv i) (primeDiv i) = q := row_prime h i i
    simp only [T, map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul, ff,
      h.pairing_comm F (primeDiv i), ii, show h.pairing (primeDiv i) F = u from rfl]
    ring
  have strict (j) (hor : 0 < horizontalDegree (onPrime r.g j)) : 0 < row h j T := by
    have jp := f.meeting hor
    have bound : row h j Δ ≤ h.entry j j := by
      have a := (numTrivial_rows h).mp num j
      rw [map_add] at a
      have b := th.adjunction j
      have c := gen j hor
      omega
    have zero : 0 ≤ h.entry j j := by
      rcases (eff j).eq_or_lt with eq | pos
      · exact (away_nonneg h eff eq.symm).trans bound
      exact nn j hor pos
    have le : row h j (primeDiv i) ≤ h.entry j j := by
      have rest (l) : 0 ≤ (Δ - primeDiv i) l := by
        by_cases eq : l = i
        · simp [eq, primeDiv]; omega
        simpa [primeDiv, Finsupp.single_eq_of_ne eq] using eff l
      have lo := (mul_nonneg (rest j) zero).trans (row_lower h rest j)
      rw [map_sub] at lo
      exact (sub_nonneg.mp lo).trans bound
    have cmp : u ^ 2 * h.entry j j ≤ row h j F * row h j T := by
      rw [formula]
      have e := f.index_bound t th r.negative (primeDiv i) (primeDiv j)
      rw [show h.pairing (primeDiv j) (primeDiv j) = h.entry j j from row_prime h j j,
        show h.pairing (primeDiv i) (primeDiv i) = q from row_prime h i i] at e
      exact e
    rcases zero.eq_or_lt with z | pos
    · have lo := mul_nonpos_of_nonneg_of_nonpos (mul_pos (by decide : (0 : ℤ) < 2) up).le
        (le.trans z.ge)
      have neg : row h j T < 0 := by rw [formula]; exact sub_neg.mpr (lo.trans_lt (mul_pos big jp))
      exact ((mul_neg_of_pos_of_neg jp neg).not_ge
        ((mul_nonneg (sq_nonneg _) zero).trans cmp)).elim
    exact pos_of_mul_pos_right ((mul_pos (pow_pos up 2) pos).trans_le cmp) jp.le
  have nef (j) : 0 ≤ row h j T := by
    by_cases hor : 0 < horizontalDegree (onPrime r.g j)
    · exact (strict j hor).le
    have ji : j ≠ i := by rintro rfl; exact hor hd
    rw [formula, f.row_formula, Nat.eq_zero_of_not_pos hor, Nat.cast_zero, zero_mul,
      mul_zero, sub_zero, row_prime]
    exact mul_nonneg (mul_pos (by decide) up).le (h.entry_facts ji).2
  have neg : h.pairing K T < 0 := by
    have z := numTrivial_pair h num T
    rw [map_add, LinearMap.add_apply] at z
    have := positive_component eff nef coeff (strict i hd)
    omega
  obtain ⟨j, hor, eq⟩ := f.horizontal_effective t th nef sq neg tf
  exact (strict j hor).ne' eq

end Surfaces.Eff
