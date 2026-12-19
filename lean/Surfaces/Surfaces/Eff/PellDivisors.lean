/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PositivePrimes
import Mathlib.NumberTheory.Pell

/-! # Integral divisor classes of bounded nonpositive square

For a positive integer d we need arbitrarily large x, y with
−d ≤ x² − d y² ≤ 0. For nonsquare d, interchange the coordinates
of a positive Pell solution and multiply the first one by d. This
avoids taking limits of numerical classes.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

private theorem pell_large {d : ℤ} (hd : 0 < d) (ns : ¬ IsSquare d) (N : ℤ) :
    ∃ a : Pell.Solution₁ d, 0 < a.x ∧ 0 < a.y ∧ N < a.y := by
  obtain ⟨a, hx, hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hd ns
  suffices ∀ n : ℕ, ∃ b : Pell.Solution₁ d, 0 < b.x ∧ (n : ℤ) < b.y by
    obtain ⟨b, bx, by'⟩ := this N.toNat
    exact ⟨b, bx, by omega, by omega⟩
  intro n
  induction n with
  | zero => exact ⟨a, by omega, by simpa⟩
  | succ n ih =>
    obtain ⟨b, bx, by'⟩ := ih
    have pos : 0 < b.y := by omega
    refine ⟨a * b, Pell.Solution₁.x_mul_pos (by omega) bx, ?_⟩
    rw [Pell.Solution₁.y_mul]
    have inc := mul_pos hy bx
    have := le_mul_of_one_le_left pos.le hx.le
    omega

theorem bounded_norm {d : ℤ} (hd : 0 < d) (N : ℤ) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ N < x ∧ -d ≤ x ^ 2 - d * y ^ 2 ∧
      x ^ 2 - d * y ^ 2 ≤ 0 := by
  by_cases h : IsSquare d
  · obtain ⟨z, eq⟩ := h
    have hz : 0 < |z| := abs_pos.mpr (by intro e; rw [e, zero_mul] at eq; omega)
    let y := |N| + 1
    have pos : 0 < y := by unfold y; positivity
    have greater : N < y := lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
    have le := le_mul_of_one_le_left pos.le (show 1 ≤ |z| by omega)
    have sq : (|z| * y) ^ 2 - d * y ^ 2 = 0 := by
      rw [mul_pow, sq_abs, sq z, ← eq, sub_self]
    exact ⟨|z| * y, y, by omega, pos, by omega, by omega, by omega⟩
  obtain ⟨a, hx, hy, big⟩ := pell_large hd h N
  have large := le_mul_of_one_le_left hy.le (show 1 ≤ d by omega)
  have sq : (d * a.y) ^ 2 - d * a.x ^ 2 = -d := by
    rw [a.prop_x]
    ring
  exact ⟨d * a.y, a.x, by omega, hx, by omega, sq.ge, by omega⟩

end Surfaces.Eff
