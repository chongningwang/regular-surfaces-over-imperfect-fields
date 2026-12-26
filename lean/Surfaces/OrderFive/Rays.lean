/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.LaurentSupport

/-! # Monomial criteria for the four charts and their sides -/

open Red61 Red61.Fields Red61.Charts Red61.Fan Red61.Contraction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Red61.AffineGluing
open Red61.FrobeniusDescent

namespace Surfaces.Eff.OrderFive.Residue

noncomputable section

def ray : Fin 4 → Lattice := ![(1, 0), (0, 1), (-1, -2), (-2, -5)]
def loss : Fin 4 → ℤ := ![0, 0, 1, 3]
abbrev wt (i : Fin 4) := value (ray i)
abbrev sideRing (i : Fin 4) := pair (i - 1) i

private theorem mult {E : Subalgebra k K} {u : Lattice} (h : monomial u ∈ E)
    (n : ℤ) (hn : 0 ≤ n) : monomial (n • u) ∈ E := by
  rw [monomial_zsmul, ← Int.toNat_of_nonneg hn, zpow_natCast]
  exact E.pow_mem h _

theorem chart_mem (i : Fin 4) (v : Lattice) (h : 0 ≤ wt i v) (g : 0 ≤ wt (i + 1) v) :
    monomial v ∈ Red61.Contraction.ring i := by
  fin_cases i <;> norm_num [wt, ray, value, Fin.reduceFinMk] at h g
  · exact (show inCoordinates 0 v = v by ext <;> simp [inCoordinates, first, second]) ▸
      regular_monomial_mem 0 v h g
  · have e : inCoordinates 3 (-v.1 - 2 * v.2, v.2) = v := by
      ext <;> simp [inCoordinates, first, second]; ring
    rw [← e]
    exact regular_monomial_mem 3 _ (by dsimp; omega) h
  · have e : inCoordinates 5 (-2 * v.1 - 5 * v.2, -v.1 - 2 * v.2) = v := by
      ext <;> simp [inCoordinates, first, second] <;> ring
    rw [← e]
    exact regular_monomial_mem 5 _ (by dsimp; omega) (by dsimp; omega)
  · let a := v.1 / 5
    let b := v.1 % 5 / 2
    let d := v.1 % 5 % 2
    let e := -v.2 - 2 * a - b - d
    have eq : v = a • coneExponent 3 + b • coneExponent 2 +
        d • coneExponent 1 + e • coneExponent 0 := by
      ext <;> simp [coneExponent, a, b, d, e] <;> omega
    rw [eq, monomial_mul, monomial_mul, monomial_mul]
    exact coneRing.mul_mem (coneRing.mul_mem (coneRing.mul_mem
      (mult (cone_generator_mem 3) a (by unfold a; omega))
      (mult (cone_generator_mem 2) b (by unfold b; omega)))
      (mult (cone_generator_mem 1) d (by unfold d; omega)))
      (mult (cone_generator_mem 0) e (by unfold e d b a; omega))

theorem side_mem (i : Fin 4) (v : Lattice) (h : 0 ≤ wt i v) :
    monomial v ∈ sideRing i := by
  suffices ∃ u : Lattice, 0 ≤ wt (i - 1) u ∧ 0 ≤ wt i u ∧
      0 ≤ wt i (v - u) ∧ 0 ≤ wt (i + 1) (v - u) by
    obtain ⟨u, a, b, c, d⟩ := this
    have m := chart_mem (i - 1) u a (by simpa using b)
    rw [← sub_add_cancel v u, monomial_mul]
    exact (sideRing i).mul_mem
      ((show Red61.Contraction.ring i ≤ sideRing i from le_sup_right) (chart_mem i _ c d))
      ((show Red61.Contraction.ring (i - 1) ≤ sideRing i from le_sup_left) m)
  fin_cases i
  · use (0, min 0 v.2)
    norm_num [wt, ray, value, Fin.reduceFinMk] at *; omega
  · use (max 0 (v.1 + 2*v.2), 0)
    norm_num [wt, ray, value, Fin.reduceFinMk] at *; omega
  · use min 0 (-2 * v.1 - 5 * v.2) • ((2, -1) : Lattice)
    norm_num [wt, ray, value, Fin.reduceFinMk] at *; omega
  · use max 0 (-v.1 - 2 * v.2) • ((-5, 2) : Lattice)
    norm_num [wt, ray, value, Fin.reduceFinMk] at *; omega


theorem derivative_side (i : Fin 4) (n : ℕ) (a : k) (v : Lattice)
    (h : n * loss i ≤ wt i v) : delta^[n] (term a v) ∈ sideRing i := by
  induction n generalizing a v with
  | zero =>
    exact (sideRing i).mul_mem ((sideRing i).algebraMap_mem a) (side_mem i _ (by simpa using h))
  | succ n ih =>
    have add (x y : K) : delta^[n] (x + y) = delta^[n] x + delta^[n] y :=
      by
        have e := map_add (delta.toLinearMap ^ n) x y
        simp only [pow_apply_eq_iterate] at e
        exact e
    rw [Function.iterate_succ_apply, term, delta_term, add, add]
    have bounds : n * loss i ≤ wt i v ∧ n * loss i ≤ wt i ((1, 0) + v) ∧
        (v.1 = 0 ∨ n * loss i ≤ wt i (v + (-1, 1))) := by
      fin_cases i <;> norm_num [wt, value, ray, loss] at * <;> omega
    refine (sideRing i).add_mem ((sideRing i).add_mem (ih _ _ bounds.1)
      (ih _ _ bounds.2.1)) ?_
    rcases bounds.2.2 with e|e
    · simp [e, Function.iterate_fixed (map_zero delta)]
    exact ih _ _ e

end
end Surfaces.Eff.OrderFive.Residue
