/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Resolution.PrimeDegree
public import Surfaces.Red.Models.Resolution.Horizontal

/-! # The horizontal prime of Lemma 4.4 with its actual map to the base -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface LineBundleClass

universe u

variable {k : Type u} [Field k] {A B : Model k} {Z : Scheme.{u}} {σ : A.X ⟶ Z}
  {p : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι] {r : Model.CurveRuling A B}
  {R : ExceptionalData A.regular p ι}

/-- The degree comparison needed on the indexed primes follows from numerical
agreement there with the fiber class of a degree-b divisor on the base. -/
theorem Model.CurveRuling.intersection_of_base (r : Model.CurveRuling A B)
    (R : ExceptionalData A.regular p ι) (L : LineBundleClass r.C)
    (deg : let _ : r.C.Over (Spec (.of k)) := ⟨r.base⟩
           eulerDegree k L = R.b)
    (agree : ∀ i, let _ := curveOver k (R.e i)
      row A.regular (R.e i) R.F = intersectionNumber k (r.onPrime (R.e i)) L)
    (i : ι) : row A.regular (R.e i) R.F = ↑(R.b * r.degree (R.e i)) := by
  let _ : r.C.Over (Spec (.of k)) := ⟨r.base⟩
  let _ := curveOver k (R.e i)
  rw [agree, r.projection, deg, Nat.cast_mul, mul_comm]

/-- Data before Lemma 4.4. The normalized degrees in the two fiber equations
are fixed by the maps to the base. The chosen prime is only assumed dominant. -/
structure RulingFiber (r : Model.CurveRuling A B) (σ : A.X ⟶ Z)
    (R : ExceptionalData A.regular p ι) where
  odd : R.b % 2 = 1
  dominant : IsDominant (r.onPrime (R.e R.o))
  intersection : ∀ i, row A.regular (R.e i) R.F = ↑(R.b * r.degree (R.e i))
  residualDegree : ℕ
  residualDegree_eq : A.regular.pairing R.F R.V = ↑(R.b * residualDegree)
  outside : ℕ
  fiberDegree : (p - 1) * residualDegree + ((∑ i, R.m i * r.degree (R.e i)) + outside) = 2
  canonical : R.K = A.K
  closed : ∀ i, IsClosed {σ (R.e i : A.X)}
  general : CodimensionOnePoint A.X
  fiber : R.F = Finsupp.single general 1
  fiberVertical : Contracted r.f general
  fiberOrthogonal : ∀ t, Contracted r.f t → row A.regular t R.F = 0
  W : SchemeWeilDivisor A.X
  effective : 0 ≤ W
  residual : ∀ t ∈ W.support, Contracted r.f t
  offSection : W (R.e R.o) = 0
  formula : ∀ t, row A.regular t (R.K + (p - 1) • R.F + exceptional R.e R.m + W) = 0

namespace RulingFiber

variable (I : RulingFiber r σ R)

/-- Instantiate the numerical argument with the function field degrees. -/
abbrev degrees : FiberDegrees R where
  base := by have := I.odd; omega
  degree i := r.degree (R.e i)
  dominates := (r.degree_pos_iff _).mpr I.dominant
  intersection := I.intersection
  residualDegree := I.residualDegree
  residual := I.residualDegree_eq
  outside := I.outside
  fiber := I.fiberDegree

/-- The three geometric implications in the older interface are now theorems. -/
def intersections : RulingIntersections r σ R where
  degrees := I.degrees
  odd := I.odd
  canonical := I.canonical
  closed := I.closed
  sectionCriterion := (r.isIso_iff_degree_one _).mpr
  constants := r.weight_of_isIso _
  vertical i := r.contracted_of_degree_zero (R.e i)
  general := I.general
  fiber := I.fiber
  fiberVertical := I.fiberVertical
  fiberOrthogonal := I.fiberOrthogonal
  W := I.W
  effective := I.effective
  residual := I.residual
  offSection := I.offSection
  formula := I.formula

include I in
/-- The geometric conclusions for the chosen prime and its connected exceptional locus. -/
theorem section_and_vertical (hp : 5 ≤ p) :
    IsIso (r.onPrime (R.e R.o)) ∧ weight k (R.e R.o) = 1 ∧
      ∀ i, i ≠ R.o → Contracted r.f (R.e i) := by
  have iso := (r.isIso_iff_degree_one _).mpr (I.degrees.horizontal hp).degree_one
  exact ⟨iso, r.weight_of_isIso _ iso,
    fun i ne ↦ r.contracted_of_degree_zero _ (I.degrees.vertical hp i ne)⟩

end RulingFiber
end Surfaces.Red
