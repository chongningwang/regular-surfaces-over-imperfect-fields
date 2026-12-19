/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ClearedFiber

/-! # A Cartier multiple has generic degree one

The residual divisor after subtracting the cleared fiber is effective.
Its coefficient at the horizontal exceptional section would be at most
two if the cleared fiber had degree at least two. Adjunction and the
negative self-intersection bound rule this out.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {S B Y : Scheme.{u}} [S.Over (Spec (.of k))]
  {h : RegularSurface k S} {K C E Δ F W A : SchemeWeilDivisor S} {d : ℤ}
  {p : ℕ} {μ : S ⟶ Y} {L : LineBundleClass S} {i : CodimensionOnePoint S}

theorem residual_large (th : h.SerreTheory K) (hp : 7 ≤ p)
    (neg : 4 * weight k i ≤ -h.entry i i)
    (eff : ∀ j, 0 ≤ Δ j) (eq : row h i Δ = -(p : ℤ) * row h i K) :
    2 < Δ i := by
  have w := h.weight_positive i
  have a := th.adjunction i
  have b := row_lower h eff i
  rw [eq, neg_mul] at b
  have pos : 0 < row h i K := by omega
  have low : 7 * row h i K ≤ (p : ℤ) * row h i K :=
    mul_le_mul_of_nonneg_right (by omega) pos.le
  by_contra! le
  have upper := mul_le_mul_of_nonpos_right le (show h.entry i i ≤ 0 by omega)
  omega

theorem residual_degree [IsIntegral B] {g : S ⟶ B} (hp : 7 ≤ p)
    (deg : fiberDegree g Δ = 2) (eff : ∀ j, 0 ≤ A j) (pos : 0 < A i)
    (sec : horizontalDegree (onPrime g i) = 1) (le : (p - 1) • A ≤ p • Δ)
    (high : 2 < (p • Δ - (p - 1) • A) i) : fiberDegree g A = 1 := by
  have low := fiberDegree_bound g eff i
  have a := fiberDegree_bound g (Finsupp.le_def.mp (sub_nonneg.mpr le)) i
  rw [sec, Nat.cast_one, mul_one] at low a
  rw [map_sub, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, deg] at a
  by_contra ne
  have b := mul_le_mul_of_nonneg_left (show 2 ≤ fiberDegree g A by omega)
    (Int.natCast_nonneg (p - 1))
  omega

theorem cleared_degree (c : CanonicalCycle h μ p K C E L)
    (r : NegativeRuling k S K) (hp : 7 ≤ p) (f : FullFiber h r.g F d)
    (bound : (p - 1) • F ≤ (p - 1) • C + E)
    (eff : ∀ j, 0 ≤ W j) (flat : FlatExceptional h μ (p • F + W))
    (le : (p - 1) • (p • F + W) ≤ p • ((p - 1) • C + E)) :
    fiberDegree r.g (p • F + W) = 1 := by
  let Δ := (p - 1) • C + E
  let A := p • F + W
  have deg : fiberDegree r.g Δ = 2 := c.total_degree r
  obtain ⟨i, m, coeff, pos, hor, -⟩ := horizontal_prime r.g c.full_effective
    (deg.symm ▸ (by decide : (0 : ℤ) < 2))
  have hi : 0 < Δ i := coeff.symm ▸ Int.natCast_pos.mpr pos
  have cl := c.horizontal_exceptional r (by omega) hor hi
  obtain ⟨two, sec, -⟩ := horizontal_twice f c.theory bound c.row_eq hor (by omega) hi deg
  have neg := horizontal_negative f c.theory bound c.row_eq hor hp two
  have aeff (j) : 0 ≤ A j := by
    rw [show A = p • F + W from rfl, Finsupp.add_apply]
    exact add_nonneg (scaled_effective f.effective p j) (eff j)
  have ai : 0 < A i := by
    by_contra! nn
    have w : W i = 0 := by
      have := scaled_effective f.effective p i
      rw [show A = p • F + W from rfl, Finsupp.add_apply] at nn
      have := eff i
      omega
    have low := away_nonneg h eff w
    rw [cleared_row flat cl] at low
    exact (mul_neg_of_neg_of_pos (show -(p : ℤ) < 0 by omega)
      ((h.weight_positive i).trans_le (f.meet hor))).not_ge low
  apply residual_degree hp deg aeff ai sec le
  apply residual_large c.theory hp neg (Finsupp.le_def.mp (sub_nonneg.mpr le))
  rw [map_sub, map_nsmul, map_nsmul, flat i cl, smul_zero, sub_zero, nsmul_eq_mul,
    show row h i Δ = -row h i K from by have := c.row_eq i; unfold Δ; omega,
    mul_neg, neg_mul]

/-- Adjunction forces the square of every class orthogonal to the
exceptional locus to be even, since the strict term has even coefficient. -/
theorem even_square (c : CanonicalCycle h μ p K C E L) (odd : Odd p)
    (flat : FlatExceptional h μ A) : Even (h.pairing A A) := by
  have par := adjunction_parity c.theory (D := A) (d := 1)
    (fun _ _ ↦ ⟨one_dvd _, one_dvd _⟩)
  rw [mul_one, map_add, h.pairing_comm A K] at par
  have b := numTrivial_pair h (A := K + ((p - 1) • C + E))
    (c.canonical.symm ▸ c.num) A
  rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, flat.zero c.exceptional,
    add_zero, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at b
  have even : (2 : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := by
    obtain ⟨n, rfl⟩ := odd
    omega
  have dvd := dvd_mul_of_dvd_left even (h.pairing C A)
  rw [even_iff_two_dvd]
  omega

theorem odd_fiber_obstruction [IsIntegral B] {g : S ⟶ B}
    (c : CanonicalCycle h μ p K C E L) (odd : Odd p) (f : FullFiber h g F d)
    (od : Odd d) (exc : Exceptional.Supported μ W)
    (flat : FlatExceptional h μ (p • F + W)) (deg : fiberDegree g (p • F + W) = 1) :
    False := by
  let A := p • F + W
  have sq : h.pairing A A = (p : ℤ) * d := by
    calc
      h.pairing A A = h.pairing (p • F) A + h.pairing W A := by
        rw [← LinearMap.add_apply, ← map_add]
      _ = (p : ℤ) * d := by
        rw [flat.zero exc, add_zero, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul,
          h.pairing_comm F, f.projection, deg, one_mul]
  have e := even_square c odd flat
  rw [show h.pairing (p • F + W) (p • F + W) = (p : ℤ) * d from sq] at e
  exact Int.not_even_iff_odd.mpr (((Int.odd_natCast p).mpr odd).mul od) e

end Surfaces.Eff
