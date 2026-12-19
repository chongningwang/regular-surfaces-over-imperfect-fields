/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.LaurentParts

/-! # Restriction to the overlap in the power basis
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

abbrev coeff (f : D.Chart i) (j : Fin D.r) :=
  (RootAlgebra.basis D.r (D.branch i) D.pos).repr f j

abbrev coeffL (f : D.Overlap) (j : Fin D.r) :=
  (RootAlgebra.basis D.r (aeval (T 1 : k[T;T⁻¹]) (D.branch 0)) D.pos).repr f j

abbrev ofL := Algebra.algHom k (LaurentPolynomial k) D.Overlap

theorem inc_base_zero (f : k[X]) :
    D.inc 0 (algebraMap k[X] _ f) = D.ofL (toLaurent f) := by
  have e : (D.inc 0).comp (Algebra.algHom k k[X] (D.Chart 0)) =
      D.ofL.comp (toLaurentAlg (R := k)) := by
    apply Polynomial.algHom_ext
    change D.inc 0 (D.x 0) = D.ofL (toLaurent X)
    rw [inc_x_zero, toLaurent_X]
    rfl
  exact DFunLike.congr_fun e f

theorem inc_base_one (f : k[X]) :
    D.inc 1 (algebraMap k[X] _ f) = D.ofL (invert (toLaurent f)) := by
  have e : (D.inc 1).comp (Algebra.algHom k k[X] (D.Chart 1)) =
      D.ofL.comp (invert.toAlgHom.comp toLaurentAlg) := by
    apply Polynomial.algHom_ext
    change D.inc 1 (D.x 1) = D.ofL (invert (toLaurent X))
    rw [inc_x_one, toLaurent_X, LaurentPolynomial.invert_T]
    rfl
  exact DFunLike.congr_fun e f

theorem sum_coeff (f : D.Chart i) :
    ∑ j : Fin D.r, algebraMap k[X] _ (D.coeff i f j) * D.y i ^ j.val = f :=
  RootAlgebra.expand _ _ D.pos f

theorem sum_coeffL (f : D.Overlap) :
    ∑ j : Fin D.r, D.ofL (D.coeffL f j) * D.v ^ j.val = f :=
  RootAlgebra.expand _ _ D.pos f

theorem coeff_zero (f : D.Chart 0) (j : Fin D.r) :
    D.coeffL (D.inc 0 f) j = toLaurent (D.coeff 0 f j) := by
  refine RootAlgebra.unique _ _ D.pos (fun m ↦ toLaurent (D.coeff 0 f m)) _ ?_ j
  have e := congrArg (D.inc 0) (D.sum_coeff 0 f)
  simp only [map_sum, map_mul, map_pow, D.inc_base_zero, inc_y_zero] at e
  exact e

theorem coeff_one (f : D.Chart 1) (j : Fin D.r) :
    D.coeffL (D.inc 1 f) j = negative (D.d * j.val) (D.coeff 1 f j) := by
  refine RootAlgebra.unique _ _ D.pos
    (fun m ↦ negative (D.d * m.val) (D.coeff 1 f m)) _ ?_ j
  have e := congrArg (D.inc 1) (D.sum_coeff 1 f)
  simp only [map_sum, map_mul, map_pow, D.inc_base_one, inc_y_one, mul_pow,
    ← pow_mul, ← mul_assoc] at e
  refine Eq.trans (Finset.sum_congr rfl (fun m _ ↦ ?_)) e
  change D.ofL (negative _ _) * _ = _
  have a : (D.u⁻¹).val = D.ofL (T (-1)) := rfl
  rw [negative, map_mul, a, ← map_pow, LaurentPolynomial.T_pow, mul_neg_one]

end Binary

end

end Surfaces.Eff
