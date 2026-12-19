/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryCoefficients

/-! # Functions regular on both charts are constants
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

theorem chart_constants (f : D.Chart 0) (g : D.Chart 1) (eq : D.inc 0 f = D.inc 1 g) :
    ∃ a : k, f = algebraMap k _ a ∧ g = algebraMap k _ a := by
  have e (j : Fin D.r) :
      toLaurent (D.coeff 0 f j) = negative (D.d * j.val) (D.coeff 1 g j) := by
    rw [← D.coeff_zero, ← D.coeff_one, eq]
  choose a ha hb hz using fun j ↦ common (e j)
  let z : Fin D.r := ⟨0, D.pos⟩
  have vanish (j : Fin D.r) (ne : j ≠ z) : a j = 0 :=
    hz j (mul_ne_zero D.d_pos.ne' (fun hj ↦ ne (Fin.ext hj)))
  have const {i : Fin 2} (s : D.Chart i) (h : ∀ j, D.coeff i s j = C (a j)) :
      s = algebraMap k _ (a z) := by
    rw [← D.sum_coeff i s, Finset.sum_eq_single z]
    · rw [h, show z.val = 0 from rfl, pow_zero, mul_one, IsScalarTower.algebraMap_eq k k[X]]
      rfl
    · intro j _ ne
      rw [h, vanish j ne, map_zero, map_zero, zero_mul]
    · simp
  exact ⟨a z, const f ha, const g hb⟩

end Binary

end

end Surfaces.Eff
