/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurvePencil
public import Surfaces.Eff.DoubleExamples

/-! # Product duality for proper integral curves with dualizing lines -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

open Surfaces.Red TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u


/-- Every proper integral curve has an ample line, including singular curves. -/
theorem hasAmpleLine_of_curve (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [X.IsCurveOver k] : HasAmpleLine X :=
  CurveAmple.ample k X

/-- The exterior product of two dualizing lines is dualizing on the product. -/
theorem productDuality (k : Type u) [Field k] : ProductDuality k := by
  apply ProductTrace.productDuality_of_ample
  intro A i K h
  let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  have : IsProper (A.left ↘ Spec (.of k)) := h.1
  have : A.left.IsCurveOver k := { topologicalKrullDim_eq_one := h.2.1 }
  exact hasAmpleLine_of_curve k A.left

theorem DiagonalGeometry.of_canonical {k : Type} [Field k] (h : CanonicalExists k) :
    DiagonalGeometry k :=
  ⟨h, productDuality k⟩

open Parameters

/-- The four diagonal witnesses only require existence of canonical lines on surfaces. -/
theorem diagonal_witnesses_of_canonical
    (a : CanonicalExists (Ground 2 2)) (b : CanonicalExists (Ground 2 1))
    (c : CanonicalExists (Ground 3 1)) (d : CanonicalExists (Ground 3 2)) :
    ExampleB.{0} 2 4 ∧ ExampleB.{0} 2 3 ∧ ExampleB.{0} 3 2 ∧ ExampleB.{0} 3 3 :=
  diagonal_witnesses_of_duality (.of_canonical a) (.of_canonical b)
    (.of_canonical c) (.of_canonical d)

end Surfaces.Eff
