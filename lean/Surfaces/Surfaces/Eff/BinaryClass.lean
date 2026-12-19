/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.LaurentGap

/-! # The nonzero Čech class on a binary cover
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

variable {k : Type u} [Field k] (D : Binary k) (i : Fin 2)

abbrev last (D : Binary k) : Fin D.r := ⟨D.r - 1, Nat.sub_lt D.pos one_pos⟩

abbrev term (j : Fin D.r) (a : k[T;T⁻¹]) := D.ofL a * D.v ^ j.val

/-- The class represented by y^(r-1)/x on the overlap. -/
@[expose] def generator := D.term D.last (T (-1))

theorem coeff_term (j : Fin D.r) (a : k[T;T⁻¹]) :
    D.coeffL (D.term j a) j = a := by
  let h := aeval (T 1 : k[T;T⁻¹]) (D.branch 0)
  let B := RootAlgebra.basis D.r h D.pos
  have b : D.term j a = a • B j := by
    unfold B
    rw [RootAlgebra.basis_apply, Algebra.smul_def]
    rfl
  rw [b]
  change B.repr (a • B j) j = a
  simp

theorem nonzero_class (f : D.Chart 0) (g : D.Chart 1) :
    D.generator ≠ D.inc 0 f - D.inc 1 g := by
  intro e
  have h : D.coeffL D.generator D.last =
      D.coeffL (D.inc 0 f) D.last - D.coeffL (D.inc 1 g) D.last := by
    rw [e]
    simp only [coeffL, map_sub, Finsupp.sub_apply]
  rw [generator, D.coeff_term, D.coeff_zero, D.coeff_one,
    show D.d * D.last.val = 2 by rw [Nat.mul_comm]; exact D.genus] at h
  exact gap _ _ h

theorem term_zero (j : Fin D.r) (f : k[X]) :
    D.term j (toLaurent f) = D.inc 0 (algebraMap k[X] _ f * D.y 0 ^ j.val) := by
  rw [map_mul, D.inc_base_zero, map_pow, D.inc_y_zero]

theorem term_one (j : Fin D.r) (g : k[X]) :
    D.term j (negative (D.d * j.val) g) =
      D.inc 1 (algebraMap k[X] _ g * D.y 1 ^ j.val) := by
  rw [term, negative, map_mul, map_mul, D.inc_base_one, map_pow, inc_y_one,
    mul_pow, ← pow_mul, ← mul_assoc]
  have a : (D.u⁻¹).val = D.ofL (T (-1)) := rfl
  rw [a, ← map_pow, LaurentPolynomial.T_pow, mul_neg_one]

theorem term_last (c : k) :
    D.term D.last (LaurentPolynomial.C c * T (-1)) = c • D.generator := by
  rw [term, map_mul, LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes, mul_assoc,
    Algebra.smul_def]
  rfl

end Binary

end

end Surfaces.Eff
