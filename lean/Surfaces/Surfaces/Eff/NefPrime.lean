/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Boundary

/-! # Nef prime divisors and algebraic extension
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k F : Type u} [Field k] [Field F] {X S : Scheme.{u}}
  [X.Over (Spec (.of k))] [S.Over (Spec (.of F))]
  (h : RegularSurface k X) (r : RegularSurface F S)
  {D : SchemeWeilDivisor X} {A : SchemeWeilDivisor S}

theorem numNonpos_rows : NumNonpos k X (h.line D) ↔ ∀ i, row h i D ≤ 0 := by
  constructor
  · intro n i
    let _ := curveOver k i
    have := h.prime_curve i
    rw [row, h.pairing_eq_degree]
    exact n _ (prime i).subschemeι rfl (h.curveDim i)
  intro n C _ _ j _ comm dim
  obtain ⟨i, e, iso, fac⟩ := h.curve_prime j dim
  let _ := curveOver k i
  have base : e ≫ (prime i).subscheme ↘ Spec (.of k) = C ↘ Spec (.of k) := by
    rw [comm, ← fac, Category.assoc]
    rfl
  rw [← fac, intersectionNumber_def, ← pullback_comp,
    eulerDegree_pullback_of_isIso e base, ← intersectionNumber_def, ← h.pairing_eq_degree]
  exact n i

theorem nef_rows : NumNonpos k X (h.line D)⁻¹ ↔ ∀ i, 0 ≤ row h i D := by
  have eq : h.line (-D) = (h.line D)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← h.line_add, neg_add_cancel, h.line_zero]
  simp only [← eq, numNonpos_rows, map_neg, neg_nonpos]

/-- The total transform of a prime with nonnegative square is nef, including
over a different algebraic field of constants. -/
theorem pullback_nef_prime (f : S ⟶ X) (a : Spec (.of F) ⟶ Spec (.of k))
    [IsIntegralHom a] (comm : f ≫ (X ↘ Spec (.of k)) = (S ↘ Spec (.of F)) ≫ a)
    (j : CodimensionOnePoint X) (rep : r.line A = pullback f (h.line (primeDiv j)))
    (self : 0 ≤ h.entry j j) : ∀ i, 0 ≤ row r i A := by
  have := h.proper
  have := r.proper
  rw [← nef_rows, rep, ← pullback_inv]
  apply NumNonpos.pull _ f a comm
  rw [nef_rows]
  intro i
  rw [row_prime]
  rcases eq_or_ne i j with rfl | ne
  · exact self
  exact (h.entry_facts ne).2

/-- Adjunction on the original regular surface. -/
theorem nonnegative_square {ω : InvertibleSheaf X} (can : IsCanonical k X ω)
    (num : NumTrivial k X (mk ω)) {j : CodimensionOnePoint X}
    (gen : weight k j ≤ (curveGenus k j : ℤ)) : 0 ≤ h.entry j j := by
  obtain ⟨K, rep⟩ := h.line_surjective (mk ω)
  have z := (numTrivial_rows h (A := K)).mp (rep.symm ▸ num) j
  have ad := (h.serreTheory can rep).adjunction j
  omega

end Surfaces.Eff
