/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.HorizontalDegrees
public import Surfaces.Red.Models.Resolution.Section

/-! # Applying geometric criteria after the horizontal degree computation -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface

universe u

variable {l : Type u} [Field l] {A B : Model l} {Z : Scheme.{u}} {σ : A.X ⟶ Z}
  {p : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι] {r : Model.CurveRuling A B}
  {R : ExceptionalData A.regular p ι}

/-- Geometric inputs at a chosen horizontal prime. The three implications
converting degrees to geometric facts and the parity condition are still inputs.
The degrees themselves are constrained by the intersection and fiber equations. -/
structure RulingIntersections (r : Model.CurveRuling A B) (σ : A.X ⟶ Z)
    (R : ExceptionalData A.regular p ι) where
  degrees : FiberDegrees R
  odd : R.b % 2 = 1
  canonical : R.K = A.K
  closed : ∀ i, IsClosed {σ (R.e i : A.X)}
  sectionCriterion : degrees.degree R.o = 1 → IsIso ((prime (R.e R.o)).subschemeι ≫ r.f)
  constants : IsIso ((prime (R.e R.o)).subschemeι ≫ r.f) → weight l (R.e R.o) = 1
  vertical : ∀ i, degrees.degree i = 0 → Contracted r.f (R.e i)
  general : CodimensionOnePoint A.X
  fiber : R.F = Finsupp.single general 1
  fiberVertical : Contracted r.f general
  fiberOrthogonal : ∀ t, Contracted r.f t → row A.regular t R.F = 0
  W : SchemeWeilDivisor A.X
  effective : 0 ≤ W
  residual : ∀ t ∈ W.support, Contracted r.f t
  offSection : W (R.e R.o) = 0
  formula : ∀ t, row A.regular t (R.K + (p - 1) • R.F + exceptional R.e R.m + W) = 0

namespace RulingIntersections

variable (I : RulingIntersections r σ R)

include I in
/-- Apply the degree-one criterion only after solving the two intersection equations. -/
theorem sectionIso (hp : 5 ≤ p) : IsIso ((prime (R.e R.o)).subschemeι ≫ r.f) :=
  I.sectionCriterion (I.degrees.horizontal hp).degree_one

abbrev numerical (hp : 5 ≤ p) : NumericalResolution A.regular p ι :=
  I.degrees.numerical hp I.odd (I.constants (I.sectionIso hp))

/-- Supply the section and all vertical primes to the support and special fiber proofs. -/
def ruled (hp : 5 ≤ p) : NumericalSection r σ (I.numerical hp) where
  canonical := I.canonical
  closed := I.closed
  sectionIso := I.sectionIso hp
  vertical i ne := I.vertical i (I.degrees.vertical hp i ne)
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
/-- The curve alternative is impossible using only the local intersection equations
for the three cleared divisors. -/
theorem exclude (hp : 7 ≤ p) (supports : RuledSupports l) (fibers : RuledFibers l)
    (minimal : ∀ i, IsClosed {σ (R.e i : A.X)} →
      ¬ (curveGenus l (R.e i) = 0 ∧
        A.regular.entry (R.e i) (R.e i) = -weight l (R.e i))) : False := by
  classical
  let S := I.ruled (by omega : 5 ≤ p)
  obtain ⟨support⟩ := S.support supports
  exact (I.numerical (by omega)).exclude hp support
    (S.reducible fibers (fun i ↦ minimal i (I.closed i)))

end RulingIntersections
end Surfaces.Red
