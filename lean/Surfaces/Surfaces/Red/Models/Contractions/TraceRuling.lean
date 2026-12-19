/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Curve
public import Surfaces.Red.Assembly
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent

/-! # Section rulings with duality on the base curve -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface Scheme.Modules

universe u

variable {k : Type u} [Field k] {A : Model k} {p : ℕ}

/-- Geometric data of the ruling and a trace on the section curve. -/
structure TraceRuling (A : Model k) where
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
  duality : let _ := curveOver k S
            ∃ ω : InvertibleSheaf (prime S).subscheme,
              TraceDuality k (prime S).subscheme 1 ω.obj

/-- The retraction descends exact constants to the section. -/
theorem Model.section_constants (A : Model k) (S : CodimensionOnePoint A.X)
    (g : A.X ⟶ (prime S).subscheme) (split : (prime S).subschemeι ≫ g = 𝟙 _) :
    let _ := curveOver k S
    Function.Bijective (baseRingToGlobalSections k (prime S).subscheme) := by
  intro over
  have := A.regular.prime_curve S
  refine ⟨(baseRingToGlobalSections k (prime S).subscheme).injective, fun b ↦ ?_⟩
  obtain ⟨a, eq⟩ := A.regular.constants.2 (g.appTop b)
  refine ⟨a, ?_⟩
  rw [baseRingToGlobalSections_apply]
  change ((prime S).subschemeι ≫ A.X ↘ Spec (.of k)).appTop _ = b
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← baseRingToGlobalSections_apply,
    eq, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, split]
  simp

/-- A smooth ruling makes its section regular by faithfully flat descent. -/
theorem Model.section_regular (A : Model k) (S : CodimensionOnePoint A.X)
    (g : A.X ⟶ (prime S).subscheme) (split : (prime S).subschemeι ≫ g = 𝟙 _) (sm : Smooth g) :
    TauCeti.AlgebraicGeometry.IsRegular (prime S).subscheme := by
  let _ := curveOver k S
  have := A.regular.prime_curve S
  have := Scheme.IsCurveOver.isNoetherian k (prime S).subscheme
  have := A.regular.regularScheme
  have : Surjective g :=
    ⟨fun x ↦ ⟨(prime S).subschemeι x, by rw [← Scheme.Hom.comp_apply, split]; rfl⟩⟩
  exact TauCeti.AlgebraicGeometry.IsRegular.of_flat_of_surjective g

/-- The retraction descends exact constants to the section. -/
theorem TraceRuling.constants (R : TraceRuling A) :
    let _ := curveOver k R.S
    Function.Bijective (baseRingToGlobalSections k (prime R.S).subscheme) :=
  A.section_constants R.S R.g R.section_eq

/-- Regularity descends along the smooth split map. The curve formula now
follows from the trace on the base, before any bound on the square is used. -/
def TraceRuling.toSectionRuling [ExpChar k p] (R : TraceRuling A) (hp : 3 ≤ p) :
    SectionRuling A p := by
  refine ⟨R.S, R.g, R.section_eq, R.smooth, R.over, R.V, R.vertical, R.L, R.twist, R.rep, ?_⟩
  let _ := curveOver k R.S
  have := A.regular.prime_curve R.S
  have := A.section_regular R.S R.g R.section_eq R.smooth
  obtain ⟨ω, can⟩ := R.duality
  exact CurveFormula.of_trace hp R.constants can

variable {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- One birational model with Frobenius normality or a ruling with a curve trace. -/
@[expose] def TraceModel (h : RegularSurface k X) (p : ℕ) [ExpChar k p] : Prop :=
  let _ := h.integral
  ∃ B : Model k, Nonempty (X.functionField ≃ₐ[k] B.X.functionField) ∧
    (IsNormalScheme (Limits.pullback (B.X ↘ Spec (.of k)) (frobeniusBase k p)) ∨
      (0 ≤ B.square ∧ Nonempty (TraceRuling B)))

theorem TraceModel.alternative [ExpChar k p] {h : RegularSurface k X} (hp : 3 ≤ p)
    (model : TraceModel h p) : BirationalAlternative h p := by
  have := h.integral
  obtain ⟨B, e, alt⟩ := model
  refine ⟨B, e, alt.imp_right ?_⟩
  rintro ⟨nn, ⟨R⟩⟩
  exact ⟨nn, ⟨R.toSectionRuling hp⟩⟩

end Surfaces.Red
