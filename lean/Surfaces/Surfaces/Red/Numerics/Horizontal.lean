/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Fiber and section inequalities in red, Lemmas 4.2–4.4 -/

public section

namespace Surfaces.Red

/-- Lemma 4.2. The two bounds for the anticanonical degree are incompatible. -/
theorem exclude_delPezzo {p degree : ℕ} (hp : 5 ≤ p)
    (lower : (p - 1) ^ 2 ≤ degree) (upper : degree ≤ 9) : False := by
  have h : 4 ≤ p - 1 := by omega
  have := Nat.pow_le_pow_left h 2
  omega

/-- Lemma 4.3. On the generic fiber, the movable and fixed parts have degree zero. -/
theorem vertical {p moving exceptional : ℕ} (hp : 5 ≤ p)
    (fiber : (p - 1) * moving + exceptional = 2) :
    moving = 0 ∧ exceptional = 2 := by
  have hz : moving = 0 := by
    by_contra! h
    have := Nat.mul_le_mul_left (p - 1) (show 1 ≤ moving by omega)
    omega
  rw [hz, mul_zero, zero_add] at fiber
  exact ⟨hz, fiber⟩

/-- Lemma 4.4. The two degrees of the fiber-section intersection are normalized over
different fields. Only positivity of each is used. The remainder in the fiber equation
includes every other horizontal contribution. -/
theorem horizontal {p m degree weight negSelf rest : ℕ} (hp : 5 ≤ p)
    (hm : 0 < m) (hd : 0 < degree) (hw : 0 < weight)
    (fiber : m * degree + rest = 2)
    (sectionBound : (p - 1) * weight ≤ 2 + (m - 1) * negSelf) :
    m = 2 ∧ degree = 1 ∧ rest = 0 := by
  have h : 2 ≤ m := by
    by_contra! h
    have := Nat.mul_le_mul_left (p - 1) hw
    rw [show m - 1 = 0 by omega, zero_mul] at sectionBound
    omega
  have := Nat.mul_le_mul_left m hd
  have := Nat.mul_le_mul_right degree h
  omega

end Surfaces.Red
