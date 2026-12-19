/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryCommon

/-! # The unique gap between the two ranges of Laurent exponents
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

/-- The two restrictions with transition of degree two miss T⁻¹. -/
theorem gap (f g : k[X]) :
    (T (-1) : k[T;T⁻¹]) ≠ toLaurent f - negative 2 g := by
  intro h
  have s : negative 2 g * T 1 = negative 1 g := by
    rw [negative, mul_assoc, ← LaurentPolynomial.T_add]
    norm_num [negative]
  have m := congrArg (fun z : k[T;T⁻¹] ↦ trunc (z * T 1)) h
  rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, sub_mul, s,
    map_sub, trunc_negative, ← Polynomial.toLaurent_X, ← map_mul, ← Polynomial.toLaurent_one,
    trunc_toLaurent, trunc_toLaurent] at m
  have c := congrArg (fun p : k[X] ↦ p.coeff 0) m
  simp at c

omit [Field k] in
/-- The lower powers of y have no missing exponent. The top power
has exactly one, as d(r−1) = 2. -/
theorem ranges_or_gap (D : Binary k) (j : Fin D.r) (n : ℤ) :
    0 ≤ n ∨ n ≤ -((D.d * j.val : ℕ) : ℤ) ∨ (j.val = D.r - 1 ∧ n = -1) := by
  have h : D.d * (D.r - 1) = 2 := by rw [Nat.mul_comm, D.genus]
  have le : j.val ≤ D.r - 1 := by omega
  rcases lt_or_eq_of_le le with lt | eq
  · have := Nat.mul_lt_mul_of_pos_left lt D.d_pos
    omega
  · rw [eq, h]
    omega

end Binary

end

end Surfaces.Eff
