/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Contractions.SplittingRulingOver

/-! # Descent of the relative canonical square along a finite splitting cover -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {k : Type u} [Field k] {A : Model k} {p : ℕ}

/-- A smooth ruling split by a finite dominant cover of its normal projective base.
The compatibility of relative dualizing lines is an explicit base change hypothesis.
Neither a section downstairs nor an intersection identity is part of the data. -/
structure SplittingRuling (A : Model k) where
  C : Scheme.{u}
  [base : C.Over (Spec (.of k))]
  curve : C.IsCurveOver k
  normal : IsNormalScheme C
  ample : ∃ a : LineBundleClass C, a.IsAmple
  f : A.X ⟶ C
  smooth : Smooth f
  over : f ≫ C ↘ Spec (.of k) = A.X ↘ Spec (.of k)
  B : Model k
  R : ProjectiveLineRuling B
  h : (prime R.S).subscheme ⟶ C
  finite : IsFinite h
  dominant : IsDominant h
  baseMap : h ≫ C ↘ Spec (.of k) = (prime R.S).subschemeι ≫ B.X ↘ Spec (.of k)
  φ : B.X ⟶ A.X
  cartesian : IsPullback φ R.g f h
  relative : let _ := curveOver k R.S
             ∀ (W : InvertibleSheaf C) (W' : InvertibleSheaf (prime R.S).subscheme),
               TraceDuality k C 1 W.obj → TraceDuality k (prime R.S).subscheme 1 W'.obj →
               pullback φ (A.regular.line A.K / pullback f (LineBundleClass.mk W)) =
                 B.regular.line B.K / pullback R.g (LineBundleClass.mk W')

attribute [instance] SplittingRuling.base

namespace SplittingRuling

variable (S : SplittingRuling A)

/-- Regard a cover defined over the ground field as a special case of
descent with a possibly larger constant field. -/
@[expose] def toOver : SplittingRulingOver A k where
  C := S.C
  base := S.base
  curve := S.curve
  normal := S.normal
  ample := S.ample
  f := S.f
  smooth := S.smooth
  over := S.over
  B := S.B
  R := S.R
  h := S.h
  finite := S.finite
  dominant := S.dominant
  φ := S.φ
  cartesian := S.cartesian
  relative := S.relative

/-- Exact constants descend from the split section along the dominant curve map. -/
theorem constants : Function.Bijective (baseRingToGlobalSections k S.C) :=
  S.toOver.constants

/-- The base change has the same positive rank as the curve cover. -/
theorem cover :
    Flat S.h ∧ IsFinite S.φ ∧ Flat S.φ ∧ S.φ.IsOver (Spec (.of k)) ∧
    ∃ n : ℕ, 0 < n ∧ (∀ c, S.h.finrank c = n) ∧ ∀ x, S.φ.finrank x = n := by
  obtain ⟨flat, fin, flat', rank⟩ := S.toOver.cover
  refine ⟨flat, fin, flat', ⟨?_⟩, rank⟩
  rw [← S.over, ← Category.assoc, S.cartesian.w, Category.assoc, S.baseMap, S.R.over]

/-- Descent by cancellation of the common positive degree. Here F represents
the pullback of the dualizing line on C. No sign condition on K² is used. -/
theorem relative_pairings {W : InvertibleSheaf S.C} (can : TraceDuality k S.C 1 W.obj)
    {F : SchemeWeilDivisor A.X} (rep : A.regular.line F = pullback S.f (LineBundleClass.mk W)) :
    A.regular.pairing (A.K - F) (A.K - F) = 0 ∧
    A.regular.pairing (A.K - F) F = -2 * curveCanonicalDegree k S.C :=
  S.toOver.relative_pairings can rep

/-- The canonical square on the original, possibly nonsplit ruling. -/
theorem square : A.square = -4 * curveCanonicalDegree k S.C :=
  S.toOver.square

include S in
theorem reduced [ExpChar k p] (hp : 5 ≤ p) (nonneg : 0 ≤ A.square) :
    GeometricallyReduced (A.X ↘ Spec (.of k)) :=
  S.toOver.reduced hp nonneg

end SplittingRuling

variable {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The birational alternative allowing a finite splitting cover. -/
@[expose] def SplittingModel (h : RegularSurface k X) (p : ℕ) [ExpChar k p] : Prop :=
  let _ := h.integral
  ∃ B : Model k, Nonempty (X.functionField ≃ₐ[k] B.X.functionField) ∧
    (IsNormalScheme (Limits.pullback (B.X ↘ Spec (.of k)) (frobeniusBase k p)) ∨
      (0 ≤ B.square ∧ Nonempty (SplittingRuling B)))

/-- Every ground-field splitting model also works with a variable field of constants. -/
theorem SplittingModel.withExtension [ExpChar k p] {h : RegularSurface k X}
    (model : SplittingModel h p) : SplittingModelWithExtension h p := by
  have := h.integral
  obtain ⟨B, e, alt⟩ := model
  refine ⟨B, e, alt.imp_right ?_⟩
  rintro ⟨nn, ⟨S⟩⟩
  exact ⟨nn, k, inferInstance, ⟨S.toOver⟩⟩

theorem SplittingModel.reduced [ExpChar k p] {h : RegularSurface k X}
    (model : SplittingModel h p)
    (hp : 7 ≤ p) : GeometricallyReduced (X ↘ Spec (.of k)) :=
  model.withExtension.reduced hp

end Surfaces.Red
