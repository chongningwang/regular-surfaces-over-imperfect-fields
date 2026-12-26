/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AntiNefProgram
public import Surfaces.Eff.HorizontalSquare

/-! # A large fiber in an anti-nef boundary forces a horizontal component

If the boundary is vertical, every horizontal prime has positive square by
adjunction. Reflecting the nef remainder along the fiber produces an isotropic
nef divisor positive on every horizontal prime. Riemann–Roch rules this out.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K Δ F : SchemeWeilDivisor X} {p : ℕ} {d : ℤ}
  (r : NegativeRuling k X K) (th : h.SerreTheory K) (f : FullFiber h r.g F d)
  (hp : 5 ≤ p) (bound : (p - 1) • F ≤ Δ) (rows : ∀ i, row h i (K + Δ) ≤ 0)

include th f hp bound rows

theorem horizontal_of_antiNef : 0 < fiberDegree r.g Δ := by
  obtain ⟨H, t⟩ := r.test h
  have eff (j) := (scaled_effective f.effective _ j).trans (Finsupp.le_def.mp bound j)
  by_contra! le
  have vert := le_antisymm le (fiberDegree_nonneg r.g eff)
  let D := -(K + Δ)
  have nef (j) : 0 ≤ row h j D := by
    unfold D
    rw [map_neg]
    exact neg_nonneg.mpr (rows j)
  let u := h.pairing D F
  let q := h.pairing D D
  have up : 0 < u := by
    unfold u D
    rw [f.projection, map_neg, map_add, r.degree th, vert]
    exact mul_pos (by decide) f.positive
  have nn : 0 ≤ q := t.nef_square th nef
  let T := (2 * u) • D - q • F
  have ff : h.pairing F F = 0 := by rw [f.projection, f.vertical, zero_mul]
  have tf : 0 < h.pairing T F := by
    simp only [T, map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply,
      smul_eq_mul, ff, mul_zero, sub_zero]
    exact mul_pos (mul_pos (by decide) up) up
  have formula (j) : row h j T = 2 * u * row h j D - q * row h j F := by
    simp only [T, map_sub, map_zsmul, smul_eq_mul]
  have sq : h.pairing T T = 0 := by
    simp only [T, map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      ff, h.pairing_comm F D]
    unfold u q
    ring
  have strict (j) (hor : 0 < horizontalDegree (onPrime r.g j)) : 0 < row h j T := by
    have low := row_with_fiber f bound hor
    rw [coeff_zero_of_vertical eff vert hor, zero_mul, zero_add] at low
    have a := rows j
    rw [map_add] at a
    have b := th.adjunction j
    have w := h.weight_positive j
    have high : 4 * weight k j ≤ ((p - 1 : ℕ) : ℤ) * row h j F :=
      mul_le_mul (by omega) (f.meet hor) w.le (Nat.cast_nonneg _)
    have pos : 0 < h.entry j j := by omega
    have cmp : u ^ 2 * h.entry j j ≤ row h j F * row h j T := by
      rw [formula]
      have e := f.index_bound t th r.negative D (primeDiv j)
      rw [show h.pairing (primeDiv j) (primeDiv j) = h.entry j j from row_prime h j j] at e
      exact e
    exact pos_of_mul_pos_right ((mul_pos (pow_pos up 2) pos).trans_le cmp) (f.nef j)
  have nt (j) : 0 ≤ row h j T := by
    by_cases hor : 0 < horizontalDegree (onPrime r.g j)
    · exact (strict j hor).le
    rw [formula, f.row_formula, Nat.eq_zero_of_not_pos hor, Nat.cast_zero, zero_mul,
      mul_zero, sub_zero]
    exact mul_nonneg (mul_pos (by decide) up).le (nef j)
  have dt : 0 ≤ h.pairing D T := by
    simp only [T, map_sub, map_zsmul, smul_eq_mul]
    change 0 ≤ 2 * u * q - q * u
    nlinarith [mul_nonneg up.le nn]
  have neg : h.pairing K T < 0 := by
    have a := pair_nonneg h (Finsupp.le_def.mp (sub_nonneg.mpr bound)) nt
    rw [map_sub h.pairing, LinearMap.sub_apply, map_nsmul h.pairing, LinearMap.smul_apply,
      nsmul_eq_mul,
      h.pairing_comm F T] at a
    have b := mul_pos (show (0 : ℤ) < (p - 1 : ℕ) by omega) tf
    unfold D at dt
    rw [map_neg h.pairing, LinearMap.neg_apply, map_add h.pairing, LinearMap.add_apply] at dt
    omega
  obtain ⟨j, hor, eq⟩ := f.horizontal_effective t th nt sq neg tf
  exact (strict j hor).ne' eq

omit hp bound in
/-- A horizontal prime orthogonal to the corrected class forces numerical
triviality once the boundary has exhausted the generic degree. -/
theorem trivial_of_horizontal (deg : fiberDegree r.g Δ = 2)
    {i : CodimensionOnePoint X} (hor : 0 < horizontalDegree (onPrime r.g i))
    (orth : row h i (K + Δ) = 0) : NumTrivial k X (h.line (K + Δ)) := by
  obtain ⟨H, t⟩ := r.test h
  let D := -(K + Δ)
  have nef (j) : 0 ≤ row h j D := by
    unfold D
    rw [map_neg]
    exact neg_nonneg.mpr (rows j)
  have zero : h.pairing F D = 0 := by
    unfold D
    rw [h.pairing_comm, f.projection, map_neg, map_add, r.degree th, deg]
    simp
  let n : ℤ := (h.entry i i).natAbs + 1
  have pos : 0 < n := by unfold n; omega
  let P := primeDiv i + n • F
  have big : 0 < h.pairing P P := by
    have ff : h.pairing F F = 0 := by rw [f.projection, f.vertical, zero_mul]
    have ii : h.pairing (primeDiv i) (primeDiv i) = h.entry i i := row_prime h i i
    have a : n ≤ n * h.pairing (primeDiv i) F := le_mul_of_one_le_right pos.le (f.meeting hor)
    simp only [P, map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply,
      smul_eq_mul, h.pairing_comm F (primeDiv i), ii, ff, mul_zero, add_zero]
    unfold n at *
    omega
  have ph : 0 < h.pairing P H := by
    have nn := pair_nonneg h f.effective (fun j ↦ (t.positive j).le)
    rw [show P = primeDiv i + n • F from rfl, map_add, LinearMap.add_apply, map_zsmul,
      LinearMap.smul_apply, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (t.positive i) (mul_nonneg pos.le nn)
  rw [← pairing_zero_iff]
  by_contra ne
  have lt := t.big_nef_pair th big ph nef (by unfold D; rwa [map_neg, neg_ne_zero])
  rw [show P = primeDiv i + n • F from rfl, map_add h.pairing, LinearMap.add_apply,
    map_zsmul h.pairing, LinearMap.smul_apply, zero, smul_zero, add_zero] at lt
  change 0 < row h i (-(K + Δ)) at lt
  rw [map_neg, orth, neg_zero] at lt
  exact lt_irrefl _ lt

theorem trivial_of_antiNef (orth : ∀ i, 0 < horizontalDegree (onPrime r.g i) →
    0 < Δ i → row h i (K + Δ) = 0) : NumTrivial k X (h.line (K + Δ)) := by
  have eff (j) := (scaled_effective f.effective _ j).trans (Finsupp.le_def.mp bound j)
  obtain ⟨i, m, coeff, pm, hor, -⟩ :=
    horizontal_prime r.g eff (horizontal_of_antiNef r th f hp bound rows)
  have hi : 0 < Δ i := coeff.symm ▸ Int.natCast_pos.mpr pm
  have a := orth i hor hi
  apply trivial_of_horizontal r th f rows _ hor a
  have low := row_with_fiber f bound hor
  have high : 4 * weight k i ≤ ((p - 1 : ℕ) : ℤ) * row h i F :=
    mul_le_mul (by omega) (f.meet hor) (h.weight_positive i).le (Nat.cast_nonneg _)
  have w := h.weight_positive i
  have b := th.adjunction i
  rw [map_add] at a
  have two : 2 ≤ Δ i := by
    by_contra! lt
    rw [show Δ i = 1 by omega, one_mul] at low
    omega
  have lo := (le_mul_of_one_le_right hi.le
    (show (1 : ℤ) ≤ horizontalDegree (onPrime r.g i) by omega)).trans (fiberDegree_bound r.g eff i)
  exact le_antisymm (r.degree_bound th rows) (two.trans lo)

end Surfaces.Eff
