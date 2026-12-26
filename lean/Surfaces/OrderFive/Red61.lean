/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import Eff.SExample
import OrderFive.Upper

/-! # Red, Theorem 6.1 via top duality on the covering surface -/

namespace Eff

open Red61 Red61.Fields Red61.Contraction AlgebraicGeometry CategoryTheory
  SurfaceLib.Canonical SurfaceLib.Projective Surfaces.Eff.OrderFive

/-- The regular projective surface over the rational function field in characteristic five
is geometrically non-reduced. Its structure sheaf represents top duality, so every canonical
sheaf is trivial and has degree zero on every proper integral curve. -/
theorem theorem_6_1_unconditional :
    Nonempty (FractionRing (MvPolynomial (Fin 2) (ZMod 5)) ≃+* ell) ∧
      IsProjectiveOver ell sToBase ∧ IsProper sToBase ∧ IsIntegral S ∧
      topologicalKrullDim S = 2 ∧
      (∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)) ∧
      Function.Bijective (globalScalarMap ell sToBase) ∧ ¬ GeometricallyReduced sToBase ∧
      (∃ K : S.Modules, Nonempty (TopDuality ell sToBase 2 K)) ∧
      ∀ (K : S.Modules) (_ : TopDuality ell sToBase 2 K),
        Nonempty (K ≅ structureSheafModule S) ∧ IsCurveNumericallyTrivial ell sToBase K := by
  obtain ⟨field, proj, prop, int, dim, reg, constants, nr⟩ := s_example
  obtain ⟨D⟩ := sDuality_iff_top.mp sDuality
  refine ⟨field, proj, prop, int, dim, reg, constants, nr, ⟨_, ⟨D⟩⟩, ?_⟩
  intro K DK
  let e := comparisonIso DK D
  exact ⟨⟨e⟩, isCurveNumericallyTrivial_of_trivial ell sToBase e⟩

end Eff
