/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Hypotheses
public import Surfaces.Red.Kummer.Pencils.GeometricLines
public import Surfaces.Red.Models.Contractions.SplittingRuling
public import Surfaces.Red.Separable.Branches
public import Surfaces.Red.Models.Contractions.ConicRuling
import all Surfaces.Red.Statements

/-! # Red, Theorem 1.2 for regular surfaces -/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [CharP k p] [ExpChar k p]

/-- Conditional proof of Theorem 1.2. For p ≥ 7 a regular projective surface
with exact constants and nef anticanonical class is geometrically integral,
assuming the three inputs in `MainHypotheses`. See `integral_small_rank` for
the unconditional result when the Frobenius degree is at most p. -/
theorem regularCase_conditional (H : MainHypotheses k X p) : RegularCase k X p :=
  regularCase_of_geometric_squares
    (geometric_squares_of_separable_classes H.finiteness) H.resolution H.classification

/-- Theorem 1.2 from the separate geometric inputs, the class group bound
and the classification of the numerically nontrivial branch. -/
theorem regularCase_of_resolution_geometry
    (finite : ClassGroupFiniteness k) (geometry : ResolutionGeometry k p)
    (classify : ClassificationHypothesis k X p) : RegularCase k X p :=
  regularCase_conditional ⟨finite, geometry.resolve, classify⟩

/-- Theorem 1.2 using only exceptional intersection equations for the three
cleared divisors, with the horizontal degrees computed in Lean. -/
theorem regularCase_of_intersection_geometry
    (finite : ClassGroupFiniteness k) (geometry : IntersectionGeometry k p)
    (classify : ClassificationHypothesis k X p) : RegularCase k X p :=
  regularCase_conditional ⟨finite, geometry.resolve, classify⟩

/-- Theorem 1.2 with the horizontal section deduced from the degree of the actual
map to the normal base. The general fiber equations remain geometric inputs. -/
theorem regularCase_of_fiber_geometry
    (finite : ClassGroupFiniteness k) (geometry : FiberGeometry k p)
    (classify : ClassificationHypothesis k X p) : RegularCase k X p :=
  regularCase_of_intersection_geometry finite geometry.intersections classify

/-- Theorem 1.2 over a separably closed ground field with parity deduced
from the residue degree of the closed point under the general fiber. -/
theorem regularCase_of_closed_fiber_geometry [IsSepClosed k]
    (finite : ClassGroupFiniteness k) (geometry : ClosedFiberGeometry k p)
    (classify : ClassificationHypothesis k X p) : RegularCase k X p := by
  intro hp
  exact regularCase_of_fiber_geometry finite (geometry.toFiberGeometry (by omega)) classify hp

/-- Theorem 1.2 with numerical finiteness on the extended surface and one
birational model over the original field in the nontrivial branch. -/
theorem regularCase_of_separable_hypotheses {K : Type u} [Field K] [Algebra k K]
    [IsSepClosure k K] [ExpChar K p] (H : SeparableHypotheses k X p K) : RegularCase k X p := by
  apply regularCase_of_branches k X p RegularSurface.irreducible
  · exact fun hp h _ can zero ↦
      H.geometry.reduced_over_base H.numerical H.canonical hp h can zero
  exact fun hp h ω can nef nz ↦ (H.model hp h ω can nef nz).reduced hp

/-- Class group finiteness supplies both numerical bounds. Termination and
classification then give the one model required over the original field. -/
theorem SeparableHypotheses.of_classification {K : Type u} [Field K] [Algebra k K]
    [IsSepClosure k K] [ExpChar K p] (hp : 7 ≤ p) (finite : ClassGroupFiniteness K)
    (geometry : ClosedFiberGeometry K p)
    (canonical : CanonicalExistence K (scalarExtension k X K))
    (classify : ClassificationHypothesis k X p) : SeparableHypotheses k X p K := by
  have := charP_of_injective_algebraMap (algebraMap k K).injective p
  have squares (r : RegularSurface K (scalarExtension k X K)) : GeometricSquares r :=
    geometric_squares_of_separable_classes finite hp r
  refine ⟨fun r ↦ r.finite_of_geometric_squares (squares r), canonical, geometry, ?_⟩
  intro seven h ω can nef nz
  have r := h.separable_extension K
  exact classify.alternative seven h (h.finite_of_extension_squares r (squares r)) can nef nz

/-- Theorem 1.2 over the original field. Only the numerically trivial branch
uses the ruling argument over a separable closure. One class group hypothesis
there supplies both termination arguments. -/
theorem regularCase_of_separable_closure (K : Type u) [Field K] [Algebra k K]
    [IsSepClosure k K] [ExpChar K p] (finite : ClassGroupFiniteness K)
    (geometry : ClosedFiberGeometry K p)
    (canonical : CanonicalExistence K (scalarExtension k X K))
    (classify : ClassificationHypothesis k X p) : RegularCase k X p := by
  intro hp
  exact regularCase_of_separable_hypotheses
    (.of_classification hp finite geometry canonical classify) hp

/-- The §4 inputs together with a model whose ruling carries duality on the
base curve. No numerical canonical formula is assumed on that curve. -/
structure CurveTraceHypotheses (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (p : ℕ) [ExpChar k p] (K : Type u) [Field K] [Algebra k K] [ExpChar K p] : Prop where
  numerical : NumericalFiniteness K (scalarExtension k X K)
  canonical : CanonicalExistence K (scalarExtension k X K)
  geometry : ClosedFiberGeometry K p
  model : 7 ≤ p → ∀ (h : RegularSurface k X) (ω : InvertibleSheaf X),
    IsCanonical k X ω → TestDegrees k X ω (· ≤ 0) → ¬ TestDegrees k X ω (· = 0) →
      TraceModel h p

/-- Theorem 1.2 with the ruling formula proved from curve duality. -/
theorem regularCase_of_curve_duality {K : Type u} [Field K] [Algebra k K]
    [IsSepClosure k K] [ExpChar K p] (H : CurveTraceHypotheses k X p K) : RegularCase k X p := by
  apply regularCase_of_separable_hypotheses (K := K)
  refine ⟨H.numerical, H.canonical, H.geometry, ?_⟩
  intro hp h ω can nef nz
  exact (H.model hp h ω can nef nz).alternative (by omega)

/-- The §4 inputs and a model over the ground field. The ruling requires
only its geometric data, including the vertical twist and the square bound. -/
structure GeometricHypotheses (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (p : ℕ) [ExpChar k p] (K : Type u) [Field K] [Algebra k K] [ExpChar K p] : Prop where
  numerical : NumericalFiniteness K (scalarExtension k X K)
  canonical : CanonicalExistence K (scalarExtension k X K)
  geometry : ClosedFiberGeometry K p
  model : 7 ≤ p → ∀ (h : RegularSurface k X) (ω : InvertibleSheaf X),
    IsCanonical k X ω → TestDegrees k X ω (· ≤ 0) → ¬ TestDegrees k X ω (· = 0) →
      GeometricModel h p

/-- Theorem 1.2 with both the dualizing trace and the canonical formula
on the base curve constructed from the geometric ruling. -/
theorem regularCase_of_geometric_model {K : Type u} [Field K] [Algebra k K]
    [IsSepClosure k K] [ExpChar K p] (H : GeometricHypotheses k X p K) : RegularCase k X p := by
  apply regularCase_of_curve_duality (K := K)
  refine ⟨H.numerical, H.canonical, H.geometry, ?_⟩
  exact fun hp h ω can nef nz ↦ (H.model hp h ω can nef nz).toTraceModel

/-- The three §4 inputs and the §5 model with the pullback identity for K + 2S. -/
structure RulingHypotheses (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (p : ℕ) [ExpChar k p] (K : Type u) [Field K] [Algebra k K] [ExpChar K p] : Prop where
  numerical : NumericalFiniteness K (scalarExtension k X K)
  canonical : CanonicalExistence K (scalarExtension k X K)
  geometry : ClosedFiberGeometry K p
  model : 7 ≤ p → ∀ (h : RegularSurface k X) (ω : InvertibleSheaf X),
    IsCanonical k X ω → TestDegrees k X ω (· ≤ 0) → ¬ TestDegrees k X ω (· = 0) →
      RulingModel h p

/-- Theorem 1.2 with the vertical divisor and the curve duality trace derived in Lean. -/
theorem regularCase_of_pullback_ruling {K : Type u} [Field K] [Algebra k K]
    [IsSepClosure k K] [ExpChar K p] (H : RulingHypotheses k X p K) : RegularCase k X p := by
  apply regularCase_of_geometric_model (K := K)
  refine ⟨H.numerical, H.canonical, H.geometry, ?_⟩
  exact fun hp h ω can nef nz ↦ (H.model hp h ω can nef nz).geometric

/-- The §4 inputs and a model with Frobenius normality or a projective line
bundle with a section and nonnegative canonical square. -/
structure ProjectiveLineHypotheses (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (p : ℕ) [ExpChar k p] (K : Type u) [Field K] [Algebra k K] [ExpChar K p] : Prop where
  numerical : NumericalFiniteness K (scalarExtension k X K)
  canonical : CanonicalExistence K (scalarExtension k X K)
  geometry : ClosedFiberGeometry K p
  model : 7 ≤ p → ∀ (h : RegularSurface k X) (ω : InvertibleSheaf X),
    IsCanonical k X ω → TestDegrees k X ω (· ≤ 0) → ¬ TestDegrees k X ω (· = 0) →
      ProjectiveLineModel h p

/-- Theorem 1.2 for the model alternative with a projective line bundle.
The proof derives the pullback identity for K + 2S from the bundle charts. -/
theorem regularCase_of_projective_line_bundle {K : Type u} [Field K] [Algebra k K]
    [IsSepClosure k K] [ExpChar K p] (H : ProjectiveLineHypotheses k X p K) :
    RegularCase k X p := by
  apply regularCase_of_pullback_ruling (K := K)
  refine ⟨H.numerical, H.canonical, H.geometry, ?_⟩
  exact fun hp h ω can nef nz ↦ (H.model hp h ω can nef nz).ruling

/-- The three §4 inputs and a §5 model allowing a finite splitting cover. -/
structure SplittingHypotheses (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (p : ℕ) [ExpChar k p] (K : Type u) [Field K] [Algebra k K] [ExpChar K p] : Prop where
  numerical : NumericalFiniteness K (scalarExtension k X K)
  canonical : CanonicalExistence K (scalarExtension k X K)
  geometry : ClosedFiberGeometry K p
  model : 7 ≤ p → ∀ (h : RegularSurface k X) (ω : InvertibleSheaf X),
    IsCanonical k X ω → TestDegrees k X ω (· ≤ 0) → ¬ TestDegrees k X ω (· = 0) →
      SplittingModel h p

/-- Theorem 1.2 with a smooth ruling that acquires a section and projective
line bundle charts on a finite cover, with relative dualizing base change. -/
theorem regularCase_of_splitting_cover {K : Type u} [Field K] [Algebra k K]
    [IsSepClosure k K] [ExpChar K p] (H : SplittingHypotheses k X p K) : RegularCase k X p := by
  apply regularCase_of_branches k X p RegularSurface.irreducible
  · exact fun hp h _ can zero ↦
      H.geometry.reduced_over_base H.numerical H.canonical hp h can zero
  exact fun hp h ω can nef nz ↦ (H.model hp h ω can nef nz).reduced hp

/-- The §4 inputs and a §5 model allowing a change of constants on the cover. -/
structure SplittingHypothesesWithExtension (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))]
    (p : ℕ) [ExpChar k p] (K : Type u) [Field K] [Algebra k K] [ExpChar K p] : Prop where
  numerical : NumericalFiniteness K (scalarExtension k X K)
  canonical : CanonicalExistence K (scalarExtension k X K)
  geometry : ClosedFiberGeometry K p
  model : 7 ≤ p → ∀ (h : RegularSurface k X) (ω : InvertibleSheaf X),
    IsCanonical k X ω → TestDegrees k X ω (· ≤ 0) → ¬ TestDegrees k X ω (· = 0) →
      SplittingModelWithExtension h p

/-- Theorem 1.2 with finite splitting and relative dualizing base change.
The constant field of the covering surface may be larger than k. -/
theorem regularCase_of_splitting_cover_with_extension {K : Type u} [Field K] [Algebra k K]
    [IsSepClosure k K] [ExpChar K p]
    (H : SplittingHypothesesWithExtension k X p K) : RegularCase k X p := by
  apply regularCase_of_branches k X p RegularSurface.irreducible
  · exact fun hp h _ can zero ↦
      H.geometry.reduced_over_base H.numerical H.canonical hp h can zero
  exact fun hp h ω can nef nz ↦ (H.model hp h ω can nef nz).reduced hp

/-- The §4 inputs and a smooth ruling that splits after a finite cover in §5. -/
structure SmoothSplittingHypotheses (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))]
    (p : ℕ) [ExpChar k p] (K : Type u) [Field K] [Algebra k K] [ExpChar K p] : Prop where
  numerical : NumericalFiniteness K (scalarExtension k X K)
  canonical : CanonicalExistence K (scalarExtension k X K)
  geometry : ClosedFiberGeometry K p
  model : 7 ≤ p → ∀ (h : RegularSurface k X) (ω : InvertibleSheaf X),
    IsCanonical k X ω → TestDegrees k X ω (· ≤ 0) → ¬ TestDegrees k X ω (· = 0) →
      SmoothSplittingModel h p

/-- Theorem 1.2 with relative canonical base change derived from the splitting square. -/
theorem regularCase_of_smooth_splitting_cover {K : Type u} [Field K] [Algebra k K]
    [IsSepClosure k K] [ExpChar K p]
    (H : SmoothSplittingHypotheses k X p K) : RegularCase k X p :=
  regularCase_of_splitting_cover_with_extension (K := K)
    ⟨H.numerical, H.canonical, H.geometry,
      fun hp h ω can nef nz ↦ (H.model hp h ω can nef nz).withExtension⟩

/-- The §4 inputs and a generic conic with the normalized pullback inputs in §5. -/
structure ConicHypotheses (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))]
    (p : ℕ) [ExpChar k p] (K : Type u) [Field K] [Algebra k K] [ExpChar K p] : Prop where
  numerical : NumericalFiniteness K (scalarExtension k X K)
  canonical : CanonicalExistence K (scalarExtension k X K)
  geometry : ClosedFiberGeometry K p
  model : 7 ≤ p → ∀ (h : RegularSurface k X) (ω : InvertibleSheaf X),
    IsCanonical k X ω → TestDegrees k X ω (· ≤ 0) → ¬ TestDegrees k X ω (· = 0) →
      ConicModel h p

/-- Theorem 1.2 with the splitting cover and section constructed from the generic conic. -/
theorem regularCase_of_generic_conic {K : Type u} [Field K] [Algebra k K]
    [IsSepClosure k K] [ExpChar K p]
    (H : ConicHypotheses k X p K) : RegularCase k X p :=
  regularCase_of_smooth_splitting_cover (K := K)
    ⟨H.numerical, H.canonical, H.geometry,
      fun hp h ω can nef nz ↦ (H.model hp h ω can nef nz).smoothSplitting⟩

end Surfaces.Red
