/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.HorizontalGenus
public import Surfaces.Eff.MovingSection

/-! # The horizontal boundary in odd characteristic

In a decomposition of a numerically anticanonical divisor into two pieces
their adjunction numbers agree. A bisection with vertical complement of
positive size must therefore have genus zero.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {S Y : Scheme.{u}} [S.Over (Spec (.of k))]
  {h : RegularSurface k S} {μ : S ⟶ Y} {K C E H V : SchemeWeilDivisor S}
  {p : ℕ} {L P : LineBundleClass S} {i : CodimensionOnePoint S}

theorem complementary_adjunction (h : RegularSurface k S)
    (num : NumTrivial k S (h.line (K + (H + V)))) :
    h.pairing H (K + H) = h.pairing V (K + V) := by
  have u := numTrivial_pair h num H
  have v := numTrivial_pair h num V
  rw [h.pairing_comm] at u v
  simp only [map_add, h.pairing_comm V H] at u v ⊢
  omega

namespace CanonicalCycle

variable (c : CanonicalCycle h μ p K C E L) (r : NegativeRuling k S K)

include c

theorem residual_zero (eq : (p - 1) • C + E = H + V) (eff : ∀ j, 0 ≤ V j)
    (deg : fiberDegree r.g H = 2) (high : 0 ≤ h.pairing H (K + H)) : V = 0 := by
  have n : NumTrivial k S (h.line (K + (H + V))) := by rw [← eq, c.canonical]; exact c.num
  have d := c.total_degree r
  rw [eq, map_add, deg] at d
  rw [complementary_adjunction h n] at high
  exact by_contradiction fun ne ↦ high.not_gt (r.vertical_adjunction c.theory eff ne (by omega))

theorem bisection (coeff : 0 < ((p - 1) • C + E) i)
    (two : horizontalDegree (onPrime r.g i) = 2)
    (gen : weight k i ≤ (curveGenus k i : ℤ)) : (p - 1) • C + E = primeDiv i := by
  let V := (p - 1) • C + E - primeDiv i
  have eff (j) : 0 ≤ V j := by
    rw [show V = _ - _ from rfl, Finsupp.sub_apply, sub_nonneg]
    by_cases e : j = i
    · rw [e, primeDiv, Finsupp.single_eq_same]
      omega
    rw [primeDiv, Finsupp.single_eq_of_ne e]
    exact c.full_effective j
  have eq : (p - 1) • C + E = primeDiv i + V := (add_sub_cancel ..).symm
  have high : 0 ≤ row h i (K + primeDiv i) := by
    rw [map_add, row_prime, c.theory.adjunction]
    omega
  have z := c.residual_zero r eq eff (by norm_num [fiberDegree_prime, two]) high
  rw [eq, z, add_zero]

theorem large_component (hp : 3 ≤ p) : ∃ j, 2 ≤ ((p - 1) • C + E) j := by
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr c.nonzero
  have pos := (c.strict.effective j).lt_of_ne (Finsupp.mem_support_iff.mp hj).symm
  refine ⟨j, ?_⟩
  rw [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  exact le_add_of_le_of_nonneg
    (le_trans (by omega : (2 : ℤ) ≤ (p - 1 : ℕ))
      (le_mul_of_one_le_right (by positivity) (by omega))) (c.effective j)

theorem odd_section [CharP k p] (hp : 3 ≤ p) (num : NumTrivial k S P) (ne : P ≠ 1)
    (coeff : 0 < ((p - 1) • C + E) i)
    (d : 0 < horizontalDegree (onPrime r.g i)) : horizontalDegree (onPrime r.g i) = 1 := by
  have bound : (horizontalDegree (onPrime r.g i) : ℤ) ≤ 2 := by
    have z := c.total_degree r
    rw [fiberDegree_sum] at z
    rw [← z]
    refine le_trans (le_mul_of_one_le_left (Int.natCast_nonneg _) (show 1 ≤
      ((p - 1) • C + E) i by omega)) ?_
    exact Finset.single_le_sum (f := fun j ↦ ((p - 1) • C + E) j *
      (horizontalDegree (onPrime r.g j) : ℤ))
      (fun j _ ↦ mul_nonneg (c.full_effective j) (Int.natCast_nonneg _))
      (Finsupp.mem_support_iff.mpr coeff.ne')
  by_contra other
  have two : horizontalDegree (onPrime r.g i) = 2 := by omega
  have nz : (horizontalDegree (onPrime r.g i) : k) ≠ 0 := by
    rw [two, Ne, CharP.cast_eq_zero_iff k p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have eq := c.bisection r coeff two (r.horizontal_genus c.theory num ne nz)
  obtain ⟨j, gt⟩ := c.large_component hp
  rw [eq, primeDiv] at gt
  by_cases e : j = i
  · rw [e, Finsupp.single_eq_same] at gt
    omega
  rw [Finsupp.single_eq_of_ne e] at gt
  omega

include r in
theorem large_ruling [CharP k p] [IsModification μ] {N : LineBundleClass Y}
    (hp : 5 ≤ p) (num : NumTrivial k S (pullback μ N)) : pullback μ N = 1 := by
  by_contra ne
  obtain ⟨j, m, e, pos, d, -⟩ := horizontal_prime r.g c.full_effective
    (by rw [c.total_degree r]; decide)
  have gt : 0 < ((p - 1) • C + E) j := by omega
  have one := c.odd_section r (by omega) num ne gt d
  exact r.nonexceptional_section c.theory num ne one (c.horizontal_exceptional r hp d gt)

end CanonicalCycle

end Surfaces.Eff
