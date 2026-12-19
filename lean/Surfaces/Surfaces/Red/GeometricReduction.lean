/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Reduction
import all Surfaces.Red.Statements
public import Surfaces.Red.Models.Bounds.NumericalFiniteness

/-! # Reduction with a single finiteness hypothesis over the algebraic closure -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [CharP k p] [ExpChar k p]

/-- For a finite witness to nonreducedness in §4, resolve its normalized base change
and supply the strict transform and terminal alternatives of `ResolveCanonical`.
The proof supplies finite generation for any proposed desingularization. -/
abbrev ResolutionHypothesis (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] (p : ℕ) [ExpChar k p] : Prop :=
  7 ≤ p → ∀ (h : RegularSurface k X) (ω : InvertibleSheaf X),
    IsCanonical k X ω → TestDegrees k X ω (· = 0) →
    ∀ (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K]
      (_base : Frobenius.HeightOne p (algebraMap k K)),
      p ^ 2 ≤ Module.finrank k K →
      (let _ := h.integral; ¬ _root_.IsReduced (K ⊗[k] X.functionField)) →
      let N := h.normalizedChange K (Spec.algebraMap k K)
      (∀ (l : Type u) [Field l] (base : N.Y ⟶ Spec (.of l)) (A : Desingularization base),
        Module.Finite ℤ A.regular.pairing.range) →
      ResolveCanonical ω N p

/-- The Picard group modulo squares on the geometric normalization suffices
for both termination arguments. The resolution construction receives the
resulting finite generation proof for each desingularization it chooses. -/
theorem regularCase_of_geometric_squares
    (squares : 7 ≤ p → ∀ h : RegularSurface k X, GeometricSquares h)
    (resolve : ResolutionHypothesis k X p)
    (classify : ClassificationHypothesis k X p) :
    RegularCase k X p := by
  intro hp
  have fg (h : RegularSurface k X) := h.finite_of_geometric_squares (squares hp h)
  refine regularCase_of_resolutions ⟨?_, fg, classify⟩ hp
  intro seven h ω can zero K field alg fin height degree bad
  apply resolve seven h ω can zero K height degree bad
  intro l field' base A
  exact h.finite_witness_resolution (fg h) height _ A

end Surfaces.Red
