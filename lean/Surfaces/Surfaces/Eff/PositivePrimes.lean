/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RulingObstruction

/-! # The positive self-intersection alternative

If a prime of the moving divisor has positive square, the square is
at least its constant-field degree. Adjunction then bounds the
coefficient by three. This argument does not use a del Pezzo degree
bound, classification of singularities, or any smoothness assumption.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {S : Scheme.{u}} [S.Over (Spec (.of k))]
  {h : RegularSurface k S} {K D : SchemeWeilDivisor S} {p : ℕ} {i : CodimensionOnePoint S}

@[expose] def PositivePrimes (h : RegularSurface k S) : Prop :=
  ∀ i, 0 < h.entry i i

theorem coefficient_bound (th : h.SerreTheory K) (eff : ∀ i, 0 ≤ D i)
    (neg : row h i K + row h i D ≤ 0) (pos : 0 < h.entry i i) : D i ≤ 3 := by
  have w : weight k i ≤ h.entry i i := by
    have dv := row_dvd h i (primeDiv i)
    rw [row_prime] at dv
    exact Int.le_of_dvd pos dv
  have a := th.adjunction i
  have b := row_lower h eff i
  by_contra! lt
  have := mul_le_mul_of_nonneg_right (show 4 ≤ D i by omega) pos.le
  omega

theorem correction_prime {A : Model k} (hp : 5 ≤ p) (c : A.Correction p) :
    ∃ i, A.regular.entry i i ≤ 0 := by
  obtain ⟨M, F, pos, ne, -, eff, eq⟩ := c
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ne
  let D := (p - 1) • M + F
  have hd (j) : 0 ≤ D j := by
    rw [show D = (p - 1) • M + F from rfl, Finsupp.add_apply]
    exact add_nonneg (scaled_effective pos _ _) (eff _)
  have neg : row A.regular i A.K + row A.regular i D ≤ 0 := by
    change A.regular.pairing (primeDiv i) _ + A.regular.pairing (primeDiv i) _ ≤ _
    rw [A.regular.pairing_comm, A.regular.pairing_comm _ D,
      show A.regular.pairing D = _ from eq.symm, map_neg, LinearMap.neg_apply, add_neg_cancel]
  refine ⟨i, le_of_not_gt fun gt ↦ ?_⟩
  have high := coefficient_bound A.serre hd neg gt
  have coeff : 1 ≤ M i := by
    have := (pos i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm
    omega
  have low := le_mul_of_one_le_right (Int.natCast_nonneg (p - 1)) coeff
  rw [show D = (p - 1) • M + F from rfl, Finsupp.add_apply, Finsupp.smul_apply,
    nsmul_eq_mul] at high
  have := eff i
  omega

theorem ResolvedChange.exclude_positive {ω : InvertibleSheaf S} (m : ResolvedChange h p ω)
    (bad : ¬ GeometricallyReduced (S ↘ Spec (.of k))) (hp : 5 ≤ p)
    {Z : Model m.b.F} (run : m.model.Reaches Z) (pt : PositivePrimes Z.regular) : False := by
  obtain ⟨i, hi⟩ := correction_prime hp (Model.transport run (m.correction bad))
  exact (pt i).not_ge hi

end Surfaces.Eff
