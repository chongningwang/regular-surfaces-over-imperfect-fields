/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Contractions.SplittingRulingOver
public import Surfaces.Red.Duality.SurfaceTrace
public import Surfaces.Red.Duality.Relative

/-! # Relative dualizing base change for the smooth ruling in §5 -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red

universe u

variable {k l : Type u} [Field k] [Field l] {A : Model k}

namespace SmoothSplittingRuling

open RegularSurface

variable (S : SmoothSplittingRuling A l)

/-- The relative canonical class commutes with passage to the splitting cover,
including a possibly inseparable extension of the field of constants. -/
theorem relative :
    let _ := curveOver l S.R.S
    ∀ (W : InvertibleSheaf S.C) (W' : InvertibleSheaf (prime S.R.S).subscheme),
      TraceDuality k S.C 1 W.obj → TraceDuality l (prime S.R.S).subscheme 1 W'.obj →
      pullback S.φ (A.regular.line A.K / pullback S.f (LineBundleClass.mk W)) =
        S.B.regular.line S.B.K / pullback S.R.g (LineBundleClass.mk W') := by
  intro over W W' can can'
  obtain ⟨flat, fin, flat', _⟩ := S.cover
  obtain ⟨alg, finite, base, sectionBase⟩ := S.constant_extension
  let _ : S.B.X.Over (Spec (.of k)) := ⟨S.φ ≫ A.X ↘ Spec (.of k)⟩
  let _ : (prime S.R.S).subscheme.Over (Spec (.of k)) := ⟨S.h ≫ S.C ↘ Spec (.of k)⟩
  have : S.φ.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : S.h.IsOver (Spec (.of k)) := ⟨rfl⟩
  have := S.finite
  have := S.smooth
  have := S.curve
  have := Scheme.IsCurveOver.isNoetherian k S.C
  have := A.regular.proper
  have := isNoetherian_of_finiteType (A.X ↘ Spec (.of k))
  have := S.B.regular.prime_curve S.R.S
  have bundle : IsProjectiveLineBundle l S.R.g := S.R.bundle
  have := S.B.section_regular S.R.S S.R.g S.R.section_eq bundle.smooth
  have : ∀ t : CodimensionOnePoint (prime S.R.S).subscheme,
      IsDiscreteValuationRing ((prime S.R.S).subscheme.presheaf.stalk
        (t : (prime S.R.S).subscheme)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  have curve : TraceDuality k (prime S.R.S).subscheme 1 W'.obj :=
    can'.restrict sectionBase fun M _ ↦
      Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver l M 1
  obtain ⟨U, hu⟩ := mk_surjective (A.regular.line A.K)
  obtain ⟨V, hv⟩ := mk_surjective (S.B.regular.line S.B.K)
  have du := A.serre.dual
  have dv := S.B.serre.dual
  rw [← hu] at du
  rw [← hv] at dv
  have surface : TraceDuality k S.B.X 2 V.obj :=
    (S.B.regular.trace_of_ranks V dv).restrict base fun M _ ↦ S.B.regular.coherent_finite M 2
  obtain ⟨i⟩ := FiniteProjection.push_dual S.h ⟨inferInstance, inferInstance⟩
    ⟨inferInstance, inferInstance⟩ can curve
  obtain ⟨j⟩ := FiniteProjection.push_dual S.φ ⟨inferInstance, inferInstance⟩
    ⟨inferInstance, inferInstance⟩ (A.regular.trace_of_ranks U du) surface
  obtain ⟨B, hb⟩ := mk_surjective (A.regular.line A.K / pullback S.f (LineBundleClass.mk W))
  obtain ⟨e⟩ := FiniteProjection.compare_lines S.cartesian B U V W W'
    (by rw [hb, div_mul_cancel, hu]) i j
  have eq := FiniteProjection.canonical_of_push A.regular S.B.regular base dv e
  rw [mk_tensorProduct, ← pullback_mk, ← pullback_mk, hb, hv] at eq
  rw [← eq, mul_div_cancel_right]

/-- Supply the derived compatibility to the numerical descent argument. -/
def toOver : SplittingRulingOver A l :=
  ⟨S.C, S.curve, S.normal, S.ample, S.f, S.smooth, S.over, S.B, S.R, S.h,
    S.finite, S.dominant, S.φ, S.cartesian, S.relative⟩

end SmoothSplittingRuling

variable {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The §5 alternative with only geometric splitting data on the ruling. -/
@[expose] def SmoothSplittingModel (h : RegularSurface k X) (p : ℕ) [ExpChar k p] : Prop :=
  let _ := h.integral
  ∃ B : Model k, Nonempty (X.functionField ≃ₐ[k] B.X.functionField) ∧
    (IsNormalScheme (Limits.pullback (B.X ↘ Spec (.of k)) (frobeniusBase k p)) ∨
      (0 ≤ B.square ∧ ∃ (l : Type u) (_ : Field l), Nonempty (SmoothSplittingRuling B l)))

theorem SmoothSplittingModel.withExtension {p : ℕ} [ExpChar k p] {h : RegularSurface k X}
    (model : SmoothSplittingModel h p) : SplittingModelWithExtension h p := by
  have := h.integral
  obtain ⟨B, e, normal | ⟨nn, l, field, ⟨ruling⟩⟩⟩ := model
  · exact ⟨B, e, .inl normal⟩
  · exact ⟨B, e, .inr ⟨nn, l, field, ⟨ruling.toOver⟩⟩⟩

end Surfaces.Red
