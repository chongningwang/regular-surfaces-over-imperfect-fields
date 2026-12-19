/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Numerics.Horizontal

/-! # Discrepancy and self-intersection in red, Lemmas 4.5–4.7

All coefficients in (1/p)ℤ are multiplied by p. We write a = p a₁, c = p c₁,
d = p d₁, n = -E₁², b = [k(b) : k]. The case p = 5 is kept in the inequalities.
-/

public section

namespace Surfaces.Red

/-- Positivity propagates through the connected exceptional locus. The diagonal term
bounds every individual off-diagonal contribution in the pullback equation. -/
theorem pullback_positive {ι : Type*} (c n : ι → ℕ) (meet : ι → ι → ℕ) (root : ι)
    (connected : ∀ j, Relation.ReflTransGen (fun i j ↦ 0 < meet i j) root j)
    (first : 0 < c root * n root)
    (cut : ∀ i j, c i * meet i j ≤ c j * n j) (j : ι) : 0 < c j := by
  induction connected j with
  | refl => exact Nat.pos_of_mul_pos_right first
  | tail _ edge ih =>
    exact Nat.pos_of_mul_pos_right (lt_of_lt_of_le (Nat.mul_pos ih edge) (cut _ _))

/-- Lemma 4.5(2), including the value of the total pullback coefficient. -/
theorem discrepancy {p a c d : ℕ} (hp : 5 ≤ p) (hc : 0 < c)
    (balance : 2 * p = a + (p - 1) * (c + d)) :
    (c + d = 1 ∧ a = p + 1) ∨ (c + d = 2 ∧ a = 2) := by
  have h : c + d ≤ 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left (p - 1) (show 3 ≤ c + d by omega)
    omega
  rcases show c + d = 1 ∨ c + d = 2 by omega with h | h <;> rw [h] at balance <;> omega

/-- Lemma 4.6. Adjunction bounds n from above and the fiber contribution bounds it
from below. The variable v records V · E₁. -/
theorem small_discrepancy {p n b v : ℕ} (hp : 5 ≤ p) (gap : p ≠ 6) (hb : 0 < b) (hn : 0 < n)
    (adj : p * n ≤ 2 * p + 2 * n)
    (sectionBound : (p - 1) * (b + v) ≤ 2 + n) :
    p = 5 ∧ b = 1 ∧ v = 0 ∧ (n = 2 ∨ n = 3) := by
  have h₁ := Nat.mul_le_mul_left (p - 1) (show 1 ≤ b + v by omega)
  have h₂ : p ≤ 5 := by
    by_contra! h
    have h₃ : 7 ≤ p := by omega
    have hn' : 4 ≤ n := by omega
    nlinarith
  have h₃ : n ≤ 3 := by nlinarith
  have h₄ := Nat.mul_le_mul_right (b + v) (show 4 ≤ p - 1 by omega)
  omega

/-- Lemma 4.7(1–2). The pullback intersection with E₁ excludes c = d = 1. -/
theorem classify {p a c d n b v : ℕ} (hp : 5 ≤ p) (gap : p ≠ 6)
    (hc : 0 < c) (hb : 0 < b) (hn : 0 < n)
    (balance : 2 * p = a + (p - 1) * (c + d))
    (adj : p * n ≤ 2 * p + a * n)
    (sectionBound : (p - 1) * (b + v) ≤ 2 + n)
    (cut : p * b ≤ c * n) :
    d = 0 ∧ ((c = 1 ∧ a = p + 1) ∨ (c = 2 ∧ a = 2 ∧ p = 5)) := by
  rcases discrepancy hp hc balance with h | ⟨h, ha⟩
  · omega
  rw [ha] at adj
  obtain ⟨hp', hb', _, hn'⟩ := small_discrepancy hp gap hb hn adj sectionBound
  have hc' : c ≠ 1 := by
    intro heq
    rw [heq, one_mul, hb', mul_one] at cut
    omega
  omega

end Surfaces.Red
