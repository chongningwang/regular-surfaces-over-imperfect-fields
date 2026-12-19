/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.CurvePresentation
public import Surfaces.Red.Models.Contractions.TraceRuling
public import Surfaces.Red.Models.Projective.ProjectiveImage

/-! # Constructing the dualizing trace on the section of a ruling -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface Scheme.Modules

universe u

variable {k : Type u} [Field k] {A : Model k} {p : ℕ}

/-- A smooth ruling with a section and a vertical representative of the twist. -/
structure GeometricRuling (A : Model k) where
  S : CodimensionOnePoint A.X
  g : A.X ⟶ (prime S).subscheme
  section_eq : (prime S).subschemeι ≫ g = 𝟙 _
  smooth : Smooth g
  over : g ≫ (prime S).subschemeι ≫ (A.X ↘ Spec (.of k)) = A.X ↘ Spec (.of k)
  V : SchemeWeilDivisor A.X
  vertical : ∀ i ∈ V.support, Contracted g i
  L : LineBundleClass (prime S).subscheme
  twist : A.regular.line (A.K + (2 : ℕ) • Finsupp.single S 1) = LineBundleClass.pullback g L
  rep : A.regular.line V = LineBundleClass.pullback g L

/-- The section inherits ampleness from the surface and regularity from the
smooth split map. Its trace is constructed before using any square bound. -/
def GeometricRuling.toTraceRuling (R : GeometricRuling A) : TraceRuling A := by
  refine ⟨R.S, R.g, R.section_eq, R.smooth, R.over, R.V, R.vertical, R.L, R.twist, R.rep, ?_⟩
  let _ := curveOver k R.S
  have := A.regular.prime_curve R.S
  have := A.section_regular R.S R.g R.section_eq R.smooth
  obtain ⟨a, amp⟩ := A.regular.ample
  exact CurveDuality.exists_trace (A.section_constants R.S R.g R.section_eq)
    (LinearSystem.ample_inverse (prime R.S).subschemeι amp)

variable {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- One model over the original field with Frobenius normality or a geometric ruling. -/
@[expose] def GeometricModel (h : RegularSurface k X) (p : ℕ) [ExpChar k p] : Prop :=
  let _ := h.integral
  ∃ B : Model k, Nonempty (X.functionField ≃ₐ[k] B.X.functionField) ∧
    (IsNormalScheme (Limits.pullback (B.X ↘ Spec (.of k)) (frobeniusBase k p)) ∨
      (0 ≤ B.square ∧ Nonempty (GeometricRuling B)))

theorem GeometricModel.toTraceModel [ExpChar k p] {h : RegularSurface k X}
    (model : GeometricModel h p) : TraceModel h p := by
  have := h.integral
  obtain ⟨B, e, alt⟩ := model
  refine ⟨B, e, alt.imp_right ?_⟩
  rintro ⟨nn, ⟨R⟩⟩
  exact ⟨nn, ⟨R.toTraceRuling⟩⟩

end Surfaces.Red
