/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MovingFiber

/-! # The unique horizontal component of a large moving boundary

A full fiber with high coefficient forces every horizontal component
to occur at least twice by adjunction. The generic degree two then
leaves exactly a single section. We retain the self-intersection bound
with the weight of the section for use with the exceptional correction.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {S B Y : Scheme.{u}} [S.Over (Spec (.of k))]
  {h : RegularSurface k S} {K C E Δ F : SchemeWeilDivisor S} {d : ℤ}
  {p : ℕ} {g : S ⟶ B} {i : CodimensionOnePoint S} {μ : S ⟶ Y} {L : LineBundleClass S}

theorem row_lower (h : RegularSurface k S) (eff : ∀ i, 0 ≤ Δ i) (i) :
    Δ i * h.entry i i ≤ row h i Δ := by
  classical
  have le : ∀ j, 0 ≤ (Δ - Δ i • primeDiv i) j := by
    intro j
    by_cases e : j = i
    · simp [e, primeDiv]
    simpa [primeDiv, Finsupp.single_eq_of_ne e] using eff j
  have nn := away_nonneg h le (i := i) (by simp [primeDiv])
  rwa [map_sub, map_zsmul, row_prime, smul_eq_mul, sub_nonneg] at nn

section

variable [IsIntegral B] (f : FullFiber h g F d) (th : h.SerreTheory K)
  (bound : (p - 1) • F ≤ Δ) (flat : ∀ j, row h j K + row h j Δ = 0)
  (pos : 0 < horizontalDegree (onPrime g i))

include f bound pos in
theorem row_with_fiber :
    Δ i * h.entry i i + ((p - 1 : ℕ) : ℤ) * row h i F ≤ row h i Δ := by
  have z := coeff_zero_of_vertical f.effective f.vertical pos
  have a := row_lower h (Finsupp.le_def.mp (sub_nonneg.mpr bound)) i
  rw [Finsupp.sub_apply, Finsupp.smul_apply, z, smul_zero, sub_zero, map_sub, map_nsmul,
    nsmul_eq_mul] at a
  omega

include f th bound flat pos in
theorem horizontal_twice (hp : 5 ≤ p) (coeff : 0 < Δ i) (deg : fiberDegree g Δ = 2) :
    Δ i = 2 ∧ horizontalDegree (onPrime g i) = 1 ∧
      2 * weight k i ≤ -h.entry i i := by
  have eff (j) := (scaled_effective f.effective _ j).trans (Finsupp.le_def.mp bound j)
  have hd := (fiberDegree_bound g eff i).trans deg.le
  have m := le_mul_of_one_le_right coeff.le
    (show (1 : ℤ) ≤ horizontalDegree (onPrime g i) by omega)
  have eq := row_with_fiber f bound pos
  have low : 4 * weight k i ≤ ((p - 1 : ℕ) : ℤ) * row h i F :=
    mul_le_mul (by omega) (f.meet pos) (h.weight_positive i).le (Nat.cast_nonneg _)
  have a := flat i
  have b := th.adjunction i
  have w := h.weight_positive i
  have two : Δ i = 2 := by
    by_contra ne
    have one : Δ i = 1 := by omega
    rw [one, one_mul] at eq
    omega
  rw [two] at eq hd
  exact ⟨two, by omega, by omega⟩

include f th bound flat pos in
theorem horizontal_negative (hp : 7 ≤ p) (two : Δ i = 2) :
    4 * weight k i ≤ -h.entry i i := by
  have eq := row_with_fiber f bound pos
  rw [two] at eq
  have low : 6 * weight k i ≤ ((p - 1 : ℕ) : ℤ) * row h i F :=
    mul_le_mul (by omega) (f.meet pos) (h.weight_positive i).le (Nat.cast_nonneg _)
  have a := flat i
  have b := th.adjunction i
  omega

end

namespace CanonicalCycle

variable (c : CanonicalCycle h μ p K C E L) (r : NegativeRuling k S K)

include c

theorem total_degree : fiberDegree r.g ((p - 1) • C + E) = 2 := by
  have z := fiberDegree_zero h r.base r.ample (D := K + ((p - 1) • C + E))
    (c.canonical.symm ▸ c.num)
  rw [map_add, r.degree c.theory] at z
  omega

theorem strict_vertical (hp : 5 ≤ p) : fiberDegree r.g C = 0 := by
  apply vertical_small r.g c.strict.effective
    (show (p - 1) • C ≤ (p - 1) • C + E from
      le_add_of_nonneg_right (Finsupp.le_def.mpr c.effective))
  rw [c.total_degree r]
  omega

theorem horizontal_exceptional (hp : 5 ≤ p) (pos : 0 < horizontalDegree (onPrime r.g i))
    (coeff : 0 < ((p - 1) • C + E) i) : IsClosed {μ (i : S)} := by
  have z := coeff_zero_of_vertical c.strict.effective (c.strict_vertical r hp) pos
  rw [Finsupp.add_apply, Finsupp.smul_apply, z, smul_zero, zero_add] at coeff
  exact c.exceptional i (Finsupp.mem_support_iff.mpr coeff.ne')

end CanonicalCycle

end Surfaces.Eff
