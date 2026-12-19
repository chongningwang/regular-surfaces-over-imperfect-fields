/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryTransition

/-! # The Laurent coordinate ring on the intersection
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial

noncomputable section

namespace Binary

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
  (D : Binary k) (i : Fin 2)
open scoped LaurentPolynomial
open LaurentPolynomial (T)

@[expose] def parameter (k : Type u) [CommRing k] : (LaurentPolynomial k)ˣ :=
  ⟨T 1, T (-1), by rw [← LaurentPolynomial.T_add]; simp,
    by rw [← LaurentPolynomial.T_add]; simp⟩

@[expose] def laurent (s : Sˣ) : LaurentPolynomial k →ₐ[k] S where
  toRingHom := LaurentPolynomial.eval₂ (algebraMap k S) s
  commutes' a := by
    rw [← LaurentPolynomial.C_eq_algebraMap]
    exact LaurentPolynomial.eval₂_C _ _ _

@[simp] theorem laurent_T (s : Sˣ) (m : ℤ) :
    laurent (k := k) s (T m) = (s ^ m).val :=
  LaurentPolynomial.eval₂_T _ _ _

theorem laurent_ext {f g : LaurentPolynomial k →ₐ[k] S}
    (h : f (T 1) = g (T 1)) : f = g := by
  have : IsScalarTower k k[X] (LaurentPolynomial k) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.algebraMap_eq,
        Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]
  apply IsLocalization.algHom_ext (Submonoid.powers (X : k[X]))
  apply Polynomial.algHom_ext
  change f (algebraMap k[X] _ X) = g (algebraMap k[X] _ X)
  rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X, h]

abbrev Overlap :=
  RootAlgebra D.r (aeval (T 1 : LaurentPolynomial k) (D.branch 0))

abbrev u : D.Overlapˣ :=
  Units.map (algebraMap (LaurentPolynomial k) D.Overlap).toMonoidHom (parameter k)

abbrev v : D.Overlap :=
  RootAlgebra.gen D.r (aeval (T 1 : LaurentPolynomial k) (D.branch 0))

theorem overlap_eq : D.v ^ D.r = aeval D.u.val (D.branch 0) := by
  rw [v, RootAlgebra.gen_pow]
  exact (aeval_algHom_apply (Algebra.algHom k (LaurentPolynomial k) D.Overlap) (T 1)
    (D.branch 0)).symm

@[expose] def overlapPoint (s : Sˣ) (t : S) (e : t ^ D.r = aeval s.val (D.branch 0)) :
    D.Overlap →ₐ[k] S :=
  RootAlgebra.lift (laurent s) t (by
    rw [← aeval_algHom_apply, laurent_T, zpow_one, e])

@[simp] theorem overlapPoint_u (s : Sˣ) (t : S) (e : t ^ D.r = aeval s.val (D.branch 0)) :
    D.overlapPoint s t e D.u.val = s.val := by
  change D.overlapPoint s t e (algebraMap (LaurentPolynomial k) _ (T 1)) = _
  rw [overlapPoint, RootAlgebra.lift_base, laurent_T, zpow_one]

@[simp] theorem overlapPoint_v (s : Sˣ) (t : S) (e : t ^ D.r = aeval s.val (D.branch 0)) :
    D.overlapPoint s t e D.v = t := RootAlgebra.lift_gen _ _ _

theorem overlap_ext {f g : D.Overlap →ₐ[k] S}
    (h : f D.u.val = g D.u.val) (e : f D.v = g D.v) : f = g :=
  AdjoinRoot.algHom_ext' (laurent_ext h) e

end Binary

end

end Surfaces.Eff
