/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Vertical
public import Surfaces.Red.Models.Contractions.GeometricRuling

/-! # The pullback condition on the canonical twist of a ruled surface -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface

universe u

variable {k : Type u} [Field k] {A : Model k} {p : ℕ}

/-- A smooth ruling with a section S for which K + 2S comes from the base. -/
structure PullbackRuling (A : Model k) where
  S : CodimensionOnePoint A.X
  g : A.X ⟶ (prime S).subscheme
  section_eq : (prime S).subschemeι ≫ g = 𝟙 _
  smooth : Smooth g
  over : g ≫ (prime S).subschemeι ≫ (A.X ↘ Spec (.of k)) = A.X ↘ Spec (.of k)
  L : LineBundleClass (prime S).subscheme
  twist : A.regular.line (A.K + (2 : ℕ) • Finsupp.single S 1) = LineBundleClass.pullback g L

/-- Picard excision supplies the vertical representative without a square bound. -/
theorem PullbackRuling.geometric (R : PullbackRuling A) : Nonempty (GeometricRuling A) := by
  let _ := curveOver k R.S
  have := A.regular.prime_curve R.S
  have := A.regular.proper
  have : IsProper (R.g ≫ (prime R.S).subschemeι ≫ (A.X ↘ Spec (.of k))) := by
    rw [R.over]
    exact A.regular.proper
  have := IsProper.of_comp R.g ((prime R.S).subschemeι ≫ (A.X ↘ Spec (.of k)))
  obtain ⟨V, vertical, rep⟩ := A.regular.vertical_pullback (A.regular.curveDim R.S).le R.g R.L
  exact ⟨⟨R.S, R.g, R.section_eq, R.smooth, R.over, V, vertical, R.L, R.twist, rep⟩⟩

variable {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The model alternative with the ruling specified by its pullback identity. -/
@[expose] def RulingModel (h : RegularSurface k X) (p : ℕ) [ExpChar k p] : Prop :=
  let _ := h.integral
  ∃ B : Model k, Nonempty (X.functionField ≃ₐ[k] B.X.functionField) ∧
    (IsNormalScheme (Limits.pullback (B.X ↘ Spec (.of k)) (frobeniusBase k p)) ∨
      (0 ≤ B.square ∧ Nonempty (PullbackRuling B)))

theorem RulingModel.geometric [ExpChar k p] {h : RegularSurface k X}
    (model : RulingModel h p) : GeometricModel h p := by
  have := h.integral
  obtain ⟨B, e, alt⟩ := model
  refine ⟨B, e, alt.imp_right ?_⟩
  rintro ⟨nn, ⟨R⟩⟩
  exact ⟨nn, R.geometric⟩

end Surfaces.Red
