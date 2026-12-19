/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalCycle

/-! # The four possibilities on a generic conic

Separate the arithmetic from all field and regularity hypotheses on
the ruling. The bisection can have either separability type.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {p m d : ℕ}

@[expose] def Configuration (p m d : ℕ) : Prop :=
  (p = 2 ∧ m = 1 ∧ (d = 1 ∨ d = 2)) ∨
  (p = 2 ∧ m = 2 ∧ d = 1) ∨ (p = 3 ∧ m = 1 ∧ d = 1)

theorem configuration (hp : 1 < p) (hm : 0 < m) (hd : 0 < d)
    (small : (p - 1) * (m * d) ≤ 2) : Configuration p m d := by
  have a := Nat.le_mul_of_pos_right (p - 1) (Nat.mul_pos hm hd)
  have b := Nat.le_mul_of_pos_left (m * d) (Nat.sub_pos_of_lt hp)
  have c := Nat.le_mul_of_pos_right m hd
  have e := Nat.le_mul_of_pos_left d hm
  have pcase : p = 2 ∨ p = 3 := by omega
  have mcase : m = 1 ∨ m = 2 := by omega
  rcases pcase with rfl | rfl <;> rcases mcase with rfl | rfl <;>
    unfold Configuration <;> simp at small ⊢ <;> omega

variable {S B : Scheme.{u}} [IsIntegral B]

theorem conic_horizontal (hp : 1 < p) {g : S ⟶ B} {C : SchemeWeilDivisor S}
    (eff : ∀ i, 0 ≤ C i) (rel : ((p - 1 : ℕ) : ℤ) * fiberDegree g C = 2) :
    ∃ (i : CodimensionOnePoint S) (m : ℕ), C i = m ∧ 0 < m ∧
      0 < horizontalDegree (onPrime g i) ∧ Configuration p m (horizontalDegree (onPrime g i)) := by
  have pos : 0 < fiberDegree g C :=
    pos_of_mul_pos_right (rel.symm ▸ (show (0 : ℤ) < 2 by decide)) (Int.natCast_nonneg _)
  obtain ⟨i, m, hi, hm, hd, low⟩ := horizontal_prime g eff pos
  have le := (mul_le_mul_of_nonneg_left low (Int.natCast_nonneg (p - 1))).trans rel.le
  exact ⟨i, m, hi, hm, hd, configuration hp hm hd (by exact_mod_cast le)⟩

theorem conic_char (hp : 1 < p) {g : S ⟶ B} {C : SchemeWeilDivisor S}
    (eff : ∀ i, 0 ≤ C i) (rel : ((p - 1 : ℕ) : ℤ) * fiberDegree g C = 2) :
    p = 2 ∨ p = 3 := by
  obtain ⟨_, _, -, -, -, c⟩ := conic_horizontal hp eff rel
  unfold Configuration at c
  omega

end Surfaces.Eff
