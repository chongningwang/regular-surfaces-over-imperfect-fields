/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Contractions.Transport

/-! # Rulings, anticanonical supports and vertical cycles in §4 -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface

universe u

namespace Model

variable {l : Type u} [Field l] {A B : Model l}

/-- A ruling on B and its pullback to A by a birational contraction. -/
structure CurveRuling (A B : Model l) where
  C : Scheme.{u}
  base : C ⟶ Spec (.of l)
  integral : IsIntegral C
  normal : IsNormalScheme C
  proper : IsProper base
  dim : topologicalKrullDim C = 1
  ε : A.X ⟶ B.X
  modification : IsModification ε
  over : ε.IsOver (Spec (.of l))
  g : B.X ⟶ C
  comm : g ≫ base = B.X ↘ Spec (.of l)
  smooth : Smooth g
  surjective : Surjective g
  fibers : ∀ c : C, IsIrreducible (g ⁻¹' {c})
  negative : ∀ i, Contracted g i → row B.regular i B.K < 0

namespace CurveRuling

variable (r : CurveRuling A B)

abbrev f := r.ε ≫ r.g

/-- The numerical data of a reducible fiber of the pulled-back ruling.
Vertical curves, including components of other fibers, have degree zero against it. -/
structure FiberCycle (s : CodimensionOnePoint A.X) where
  degree : ℤ
  pos : 0 < degree
  components : Finset (CodimensionOnePoint A.X)
  mult : CodimensionOnePoint A.X → ℕ
  positive : ∀ t ∈ components, 0 < mult t
  vertical : ∀ t ∈ components, Contracted r.f t
  neighbor : ∀ t ∈ components, ∃ v ∈ components, v ≠ t ∧
    ((prime t).subschemeι ⁻¹' (prime v).support).Nonempty
  orthogonal : ∀ i, Contracted r.f i →
    ∑ t ∈ components, (mult t : ℤ) * A.regular.entry t i = 0
  canonical : ∑ t ∈ components, (mult t : ℤ) * row A.regular t A.K = -2 * degree
  sectionDegree : ∑ t ∈ components, (mult t : ℤ) * A.regular.entry t s = degree

end CurveRuling
end Model

/-- Terminal alternative for models with an effective anticanonical correction.
It says nothing about the exceptional curves of a resolution. -/
@[expose] def TerminalRulings (l : Type u) [Field l] (p : ℕ) : Prop :=
  ∀ A B : Model l, A.Reaches B → B.Terminal → B.Correction p →
    B.Point ∨ Nonempty (Model.CurveRuling A B)

/-- An effective numerically anticanonical divisor whose only horizontal component
is a section has the incidence history of the contraction to the ruled surface. -/
@[expose] def RuledSupports (l : Type u) [Field l] : Prop :=
  ∀ {A B : Model l} (r : Model.CurveRuling A B) (D : SchemeWeilDivisor A.X),
    0 ≤ D → (∀ t, row A.regular t (A.K + D) = 0) →
    ∀ s ∈ D.support, IsIso ((prime s).subschemeι ≫ r.f) →
    (∀ t ∈ D.support, t ≠ s → Contracted r.f t) →
    SupportHistory (fun i j : D.support ↦ 0 < A.regular.entry i j)

/-- A negative vertical prime meeting a section lies in a reducible fiber.
The cycle data use only the ruling and section, independently of a resolution. -/
@[expose] def RuledFibers (l : Type u) [Field l] : Prop :=
  ∀ {A B : Model l} (r : Model.CurveRuling A B) (s i : CodimensionOnePoint A.X),
    IsIso ((prime s).subschemeι ≫ r.f) → Contracted r.f i → A.regular.entry i i < 0 →
    ((prime i).subschemeι ⁻¹' (prime s).support).Nonempty →
    ∃ T : r.FiberCycle s, i ∈ T.components

end Surfaces.Red
