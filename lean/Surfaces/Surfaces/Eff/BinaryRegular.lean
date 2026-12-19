/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RootRegular

/-! # Regular plane cubics and weighted quartics
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial

noncomputable section

namespace Binary

open RootAlgebra

variable {R : Type u} [CommRing R]

@[expose] def quartic (a b : R) : Binary R := ⟨a, b, 2, 2, 4, by decide, rfl, by decide⟩
@[expose] def plane (a b : R) : Binary R := ⟨a, b, 3, 1, 3, by decide, rfl, by decide⟩
@[expose] def cusp (b : R) : Binary R := ⟨1, b, 2, 2, 3, by decide, rfl, by decide⟩

/-- A sufficient condition stated over the coefficient ring, also usable for products. -/
@[expose] def Parameters (D : Binary R) : Prop :=
  ∀ i, ∃ δ : Derivation ℤ R[X] R[X], δ (D.branch i) = 1

theorem Parameters.chart [IsRegularRing R] {D : Binary R} (h : D.Parameters)
    (i : Fin 2) : IsRegularRing (D.Chart i) := by
  obtain ⟨δ, eq⟩ := h i
  exact RootAlgebra.regular D.r δ eq

theorem diagonal {D : Binary R} (hd : D.e = D.r * D.d)
    (s t : Derivation ℤ R R) (sa : s D.a = 1) (sb : s D.b = 0)
    (ta : t D.a = 0) (tb : t D.b = 1) : D.Parameters := by
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · refine ⟨coeffDer t, ?_⟩
    simp [branch, Derivation.leibniz, ta, tb]
  · refine ⟨coeffDer s, ?_⟩
    simp [branch, hd, Derivation.leibniz, sa, sb]

/-- On the second chart the derivatives of X + b X⁴ include X⁴ and 1 + 4b X³.
A Bézout combination gives 1 even over a non-field. -/
theorem cusp_parameters {b : R} (δ : Derivation ℤ R R) (db : δ b = 1) :
    (cusp b).Parameters := by
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · refine ⟨coeffDer δ, ?_⟩
    simp [branch, cusp, db]
  · let f := X + C b * X ^ 4
    have e : (cusp b).branch 1 = f := by norm_num [cusp, branch, f]
    have de : coeffDer δ f = X ^ 4 := by simp [f, Derivation.leibniz, db]
    have px : derivative'.restrictScalars ℤ f = 1 + 4 * C b * X ^ 3 := by
      change derivative f = _
      norm_num [f, derivative_mul, map_ofNat]
      ring
    refine ⟨(1 - 4 * C b * X ^ 3) • derivative'.restrictScalars ℤ +
      (16 * C b ^ 2 * X ^ 2) • coeffDer δ, ?_⟩
    rw [e, add_apply, smul_apply, smul_apply, px, de,
      smul_eq_mul, smul_eq_mul]
    ring

end Binary

end

end Surfaces.Eff
