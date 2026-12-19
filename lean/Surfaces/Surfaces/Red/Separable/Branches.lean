/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.ClosedFiberGeometry
public import Surfaces.Red.ResolutionReduction
public import Surfaces.Red.Separable.Reduction

/-! # Separate geometric inputs for the two branches of Theorem 1.2 -/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [ExpChar k p]

/-- Resolution data on every finite height-one change. Only zero degrees on
the original surface and finite generation of its numerical classes enter. -/
theorem ClosedFiberGeometry.resolve_change [IsSepClosed k] [Infinite k]
    (geometry : ClosedFiberGeometry k p) (hp : 7 ≤ p) (h : RegularSurface k X)
    (finite : Module.Finite ℤ h.pairing.range) {ω : InvertibleSheaf X}
    (zero : TestDegrees k X ω (· = 0)) (L : Type u) [Field L] [Algebra k L]
    [FiniteDimensional k L] (height : Frobenius.HeightOne p (algebraMap k L)) :
    ResolveCanonical ω (h.normalizedChange L (Spec.algebraMap k L)) p := by
  apply (geometry.toFiberGeometry (by omega)).intersections.resolve_change hp h ω zero L height
  intro l field base A
  exact h.finite_witness_resolution finite height _ A

/-- The trivial branch over a separably closed field uses the resolution
construction directly, without any terminal classification from §5. -/
theorem ClosedFiberGeometry.reduced [IsSepClosed k] (geometry : ClosedFiberGeometry k p)
    (hp : 7 ≤ p) (h : RegularSurface k X) (finite : Module.Finite ℤ h.pairing.range)
    {ω : InvertibleSheaf X} (can : IsCanonical k X ω) (zero : TestDegrees k X ω (· = 0)) :
    GeometricallyReduced (X ↘ Spec (.of k)) := by
  apply h.reduced_of_resolved_changes hp can zero
  intro L field alg dim height degree _bad
  have := height.infinite_base (lt_of_lt_of_le (by nlinarith) degree)
  exact geometry.resolve_change hp h finite zero L height

/-- Descend §4 to the original field. The only canonical existence input
concerns the extended surface. -/
theorem ClosedFiberGeometry.reduced_over_base {K : Type u} [Field K] [Algebra k K]
    [IsSepClosure k K] [ExpChar K p] (geometry : ClosedFiberGeometry K p)
    (finite : NumericalFiniteness K (scalarExtension k X K))
    (canonical : CanonicalExistence K (scalarExtension k X K))
    (hp : 7 ≤ p) (h : RegularSurface k X) {ω : InvertibleSheaf X}
    (can : IsCanonical k X ω) (zero : TestDegrees k X ω (· = 0)) :
    GeometricallyReduced (X ↘ Spec (.of k)) := by
  have : IsSepClosed K := IsSepClosure.sep_closed k
  apply h.reduced_of_separable hp can zero canonical
  exact fun r _ dual test ↦ geometry.reduced hp r (finite r) dual test

/-- Inputs over a chosen separable closure K for §4 and over k for §5. -/
structure SeparableHypotheses (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (p : ℕ) [ExpChar k p] (K : Type u) [Field K] [Algebra k K] [ExpChar K p] : Prop where
  numerical : NumericalFiniteness K (scalarExtension k X K)
  canonical : CanonicalExistence K (scalarExtension k X K)
  geometry : ClosedFiberGeometry K p
  model : 7 ≤ p → ∀ (h : RegularSurface k X) (ω : InvertibleSheaf X),
    IsCanonical k X ω → TestDegrees k X ω (· ≤ 0) → ¬ TestDegrees k X ω (· = 0) →
      BirationalAlternative h p

end Surfaces.Red
