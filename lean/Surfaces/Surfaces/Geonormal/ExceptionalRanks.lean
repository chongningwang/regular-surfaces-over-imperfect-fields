/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.Ruling

/-! # Counting geometric singularities in Theorem 8.1 -/

public section
namespace Surfaces.Geonormal

variable {p : ℕ}

/-- The tame potentially good case of the conductor identity in 5.13. -/
theorem tameVanishing {b d a w : ℕ} (large : 13 ≤ p) (degree : d ≤ 6)
    (small : a ≤ 1) (wild : w < d) (identity : b = d * a + w)
    (div : p - 1 ∣ b) : b = 0 := by
  by_contra h
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) div
  have := Nat.mul_le_mul_left d small
  omega

theorem residualCharacteristic (prime : p.Prime) (large : 13 ≤ p) (bound : p - 1 ≤ 21) :
    p = 13 ∨ p = 17 ∨ p = 19 := by
  have test : ∀ n : Fin 23, 13 ≤ n.val → Nat.Prime n.val →
      n.val = 13 ∨ n.val = 17 ∨ n.val = 19 := by decide
  exact test ⟨p, by omega⟩ large prime

/-- A finite family of A-type chains with total rank at most 21 has at
most one member. Its exponent, if present, is one. -/
theorem exceptionalRanks {ι : Type*} (s : Finset ι) (e : ι → ℕ)
    (large : 13 ≤ p) (pos : ∀ x ∈ s, 0 < e x)
    (rank : ∑ x ∈ s, (p ^ e x - 1) ≤ 21) (x : ι) (hx : x ∈ s) :
    e x = 1 ∧ p - 1 ≤ 21 ∧ ∀ y ∈ s, y = x := by
  classical
  have part : p ^ e x - 1 ≤ 21 :=
    (Finset.single_le_sum (f := fun y ↦ p ^ e y - 1) (fun _ _ ↦ Nat.zero_le _) hx).trans rank
  have eq : e x = 1 := by
    have := pos x hx
    by_contra ne
    have high : 13 ^ 2 ≤ p ^ e x :=
      (Nat.pow_le_pow_left large 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  rw [eq, pow_one] at part
  refine ⟨eq, part, fun y hy ↦ ?_⟩
  by_contra ne
  have pair : {y, x} ⊆ s := Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hx)
  have le := (Finset.sum_le_sum_of_subset pair (f := fun i ↦ p ^ e i - 1)).trans rank
  rw [Finset.sum_insert (by simpa using ne), Finset.sum_singleton, eq, pow_one] at le
  have low : p ^ 1 ≤ p ^ e y := Nat.pow_le_pow_right (by omega) (pos y hy)
  rw [pow_one] at low
  omega

end Surfaces.Geonormal
