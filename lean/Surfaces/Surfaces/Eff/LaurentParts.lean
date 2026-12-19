/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryFinite

/-! # The two Laurent expansions of a common section
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial
open LaurentPolynomial (T invert trunc)
open scoped LaurentPolynomial

noncomputable section

namespace Binary

variable {k : Type u} [Field k]

/-- Restriction of a coefficient of weight m from the chart at infinity. -/
@[expose] def negative (m : ℕ) (f : k[X]) : k[T;T⁻¹] :=
  invert (toLaurent f) * T (-(m : ℤ))

@[simp] theorem negative_zero (m : ℕ) : negative m (0 : k[X]) = 0 := by
  simp [negative]

theorem negative_add (m : ℕ) (f g : k[X]) :
    negative m (f + g) = negative m f + negative m g := by
  simp [negative, add_mul]

theorem negative_term (m j : ℕ) (a : k) :
    negative m (C a * X ^ j) = LaurentPolynomial.C a * T (-j - (m : ℤ)) := by
  rw [negative, toLaurent_C_mul_X_pow, map_mul, LaurentPolynomial.invert_C,
    LaurentPolynomial.invert_T, mul_assoc, ← LaurentPolynomial.T_sub]

theorem trunc_negative (m : ℕ) (f : k[X]) :
    trunc (negative m f) = if m = 0 then C (f.coeff 0) else 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [negative_add, map_add, hf, hg, coeff_add]
    split <;> simp
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial, negative_term, LaurentPolynomial.trunc_C_mul_T]
    by_cases h : m = 0
    · subst m
      cases j with
      | zero => simp [monomial_zero_left]
      | succ j =>
        rw [ite_eq_right (by omega)]
        simp [C_mul_X_pow_eq_monomial, coeff_monomial]
    · rw [ite_eq_right (by omega), ite_eq_right h]

theorem swap_negative {m : ℕ} {f g : k[X]} (eq : toLaurent f = negative m g) :
    toLaurent g = negative m f := by
  rw [negative, eq, negative, map_mul, LaurentPolynomial.involutive_invert _,
    LaurentPolynomial.invert_T, neg_neg, mul_assoc, ← LaurentPolynomial.T_add]
  simp

theorem common {m : ℕ} {f g : k[X]} (eq : toLaurent f = negative m g) :
    ∃ a, f = C a ∧ g = C a ∧ (m ≠ 0 → a = 0) := by
  have a := congrArg trunc eq
  have b := congrArg trunc (swap_negative eq)
  rw [trunc_toLaurent, trunc_negative] at a b
  by_cases e : m = 0
  · rw [ite_eq_left e] at a b
    exact ⟨_, a, by rw [a] at b; simpa using b, fun ne ↦ (ne e).elim⟩
  · rw [ite_eq_right e] at a b
    exact ⟨0, by simpa using a, by simpa using b, fun _ ↦ rfl⟩

end Binary

end

end Surfaces.Eff
