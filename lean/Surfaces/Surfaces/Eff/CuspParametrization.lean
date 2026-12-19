/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PolynomialPaths

/-! # Parametrizing a cuspidal cubic in characteristics two and three
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial

noncomputable section

variable {k : Type u} [Field k]

theorem Critical.add_pow {x : k} {n : ℕ} (h : Critical n x) (y : k) :
    (x + y) ^ n = x ^ n + y ^ n := by
  rcases h with ⟨hn, rfl | hc⟩
  · rw [zero_add, zero_pow (Nat.zero_lt_of_lt hn).ne', zero_add]
  · have : Fact n.Prime := ⟨CharP.char_is_prime_of_two_le k n hn⟩
    exact add_pow_char _ _ _

theorem Critical.map {K : Type u} [Field K] {x : k} {n : ℕ}
    (h : Critical n x) (φ : k →+* K) : Critical n (φ x) := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with rfl | c
  · exact Or.inl (map_zero φ)
  · exact Or.inr (charP_of_injective_ringHom φ.injective n)

theorem Critical.poly {x : k} {n : ℕ} (h : Critical n x) (y : k[X]) :
    (C x + y) ^ n = C x ^ n + y ^ n := by
  rcases h with ⟨hn, rfl | hc⟩
  · rw [map_zero, zero_add, zero_pow (Nat.zero_lt_of_lt hn).ne', zero_add]
  · have : Fact n.Prime := ⟨CharP.char_is_prime_of_two_le k n hn⟩
    exact add_pow_char _ _ _

namespace Binary

variable {b s t : k}

/-- The singular point is found with a single p-th root. -/
theorem cusp_point [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p = 2 ∨ p = 3) (b : k) :
    ∃ s t : k, t ^ 2 = s ^ 3 + b ∧ Critical 3 s ∧ Critical 2 t := by
  rcases hp with rfl | rfl
  · obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 2)
    exact ⟨0, y, by simpa using e, ⟨by decide, Or.inl rfl⟩, ⟨by decide, Or.inr inferInstance⟩⟩
  · obtain ⟨x, e⟩ := IsAlgClosed.exists_pow_nat_eq (-b) (by decide : 0 < 3)
    exact ⟨x, 0, by simp [e], ⟨by decide, Or.inr inferInstance⟩, ⟨by decide, Or.inl rfl⟩⟩

theorem cusp_parameter (st : t ^ 2 = s ^ 3 + b) (hs : Critical 3 s) (ht : Critical 2 t)
    {x y : k} (xy : y ^ 2 = x ^ 3 + b) :
    ∃ w : k, s + w ^ 2 = x ∧ t + w ^ 3 = y := by
  obtain ⟨u, rfl⟩ : ∃ u, s + u = x := ⟨x - s, by abel⟩
  obtain ⟨v, rfl⟩ : ∃ v, t + v = y := ⟨y - t, by abel⟩
  rw [ht.add_pow, hs.add_pow] at xy
  have rel : v ^ 2 = u ^ 3 := by linear_combination xy - st
  by_cases z : u = 0
  · have q : v = 0 := eq_zero_of_pow_eq_zero (by simpa [z] using rel : v ^ 2 = 0)
    exact ⟨0, by simp [z], by simp [q]⟩
  have e : (v / u) ^ 2 = u := by
    rw [div_pow, rel, div_eq_iff (pow_ne_zero _ z)]
    ring
  exact ⟨v / u, by rw [e], by rw [pow_succ, e, mul_div_cancel₀ _ z]⟩

end Binary

end

end Surfaces.Eff
