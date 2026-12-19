/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Contractions.GenericConic
public import Surfaces.Red.Models.Contractions.SectionImage
public import Surfaces.Red.Models.Contractions.SmoothSplitting

/-! # The normalized splitting cover in the proof of Lemma `lemma-KXC-square` -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u

namespace Conic

/-- A proper family with smooth generic conic acquires a section on the normalization
in a separable splitting field of degree at most two. Uniqueness fixes the generic value. -/
theorem splitting_cover (k : Type u) [Field k] {X C : Scheme.{u}} [C.Over (Spec (.of k))]
    [C.IsCurveOver k] {f : X ⟶ C} [IsProper f] (gen : Generic f) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra C.functionField L),
      FiniteDimensional C.functionField L ∧ Module.finrank C.functionField L ≤ 2 ∧
      Algebra.IsSeparable C.functionField L ∧ Split f L ∧
      let p := point C L
      let h := p.fromNormalization
      IsFinite h ∧ IsDominant h ∧ IsNormalScheme p.normalization ∧
      topologicalKrullDim p.normalization = 1 ∧
      ∃ a : Spec (.of L) ⟶ X, a ≫ f = p ∧
        ∃! s : p.normalization ⟶ pullback f h, s ≫ pullback.snd f h = 𝟙 _ ∧
          p.toNormalization ≫ s ≫ pullback.fst f h = a := by
  obtain ⟨L, field, alg, fin, deg, sep, split, a, ha⟩ := gen.split
  obtain ⟨finite, dom, normal, dim⟩ := cover k (C := C) L
  exact ⟨L, field, alg, fin, deg, sep, split, finite, dom, normal, dim, a, ha,
    extend k f L a ha (IsPullback.of_hasPullback _ _)⟩

/-- Remaining inputs on the actual pullback. The surface needs a regular model
over its constants with Serre duality, and the bundle charts require a section. -/
@[expose] def Presentation {Y D : Scheme.{u}} (g : Y ⟶ D) : Prop :=
  ∃ (l : Type u) (_ : Field l) (_ : D.Over (Spec (.of l))),
    let _ : Y.Over (Spec (.of l)) := ⟨g ≫ D ↘ Spec (.of l)⟩
    ∃ (r : RegularSurface l Y) (K : SchemeWeilDivisor Y), r.SerreTheory K ∧
      ∀ s : D ⟶ Y, s ≫ g = 𝟙 _ → IsProjectiveLineBundle l g

/-- Only the normalized pullbacks along small separable splitting fields are
tested. Neither the splitting extension nor a section is supplied. -/
@[expose] def Presentations {X C : Scheme.{u}} [IsIntegral C] (f : X ⟶ C) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra C.functionField L] [FiniteDimensional C.functionField L],
    Module.finrank C.functionField L ≤ 2 → Algebra.IsSeparable C.functionField L →
    Split f L → Presentation (pullback.snd f (point C L).fromNormalization)

end Conic

variable {k : Type u} [Field k] {A : Model k}

/-- The original smooth ruling, its generic conic, and the two inputs on
normalized base changes from `Conic.Presentation`. -/
structure ConicRuling (A : Model k) where
  C : Scheme.{u}
  [base : C.Over (Spec (.of k))]
  curve : C.IsCurveOver k
  normal : IsNormalScheme C
  ample : ∃ a : LineBundleClass C, a.IsAmple
  f : A.X ⟶ C
  smooth : Smooth f
  over : f ≫ C ↘ Spec (.of k) = A.X ↘ Spec (.of k)
  generic : let _ := curve; Conic.Generic f
  presentations : let _ := curve; Conic.Presentations f

attribute [instance] ConicRuling.base

/-- Construct the cover and put the extended section into the prime-divisor
representation used in the descent of the relative canonical class. -/
theorem ConicRuling.splitting (R : ConicRuling A) :
    ∃ (l : Type u) (_ : Field l), Nonempty (SmoothSplittingRuling A l) := by
  have := R.curve
  have := R.normal
  have := R.smooth
  have := A.regular.proper
  have : IsProper (R.f ≫ R.C ↘ Spec (.of k)) := by rw [R.over]; infer_instance
  have := IsProper.of_comp R.f (R.C ↘ Spec (.of k))
  obtain ⟨L, field, alg, fin, deg, sep, split, finite, dom, _, dim, _, _, s, hs, _⟩ :=
    Conic.splitting_cover k (f := R.f) R.generic
  let h := (Conic.point R.C L).fromNormalization
  let g := pullback.snd R.f h
  obtain ⟨l, fl, base, r, K, dual, charts⟩ := R.presentations L deg sep split
  let B : Model l := ⟨pullback R.f h, ⟨g ≫ _ ↘ Spec (.of l)⟩, r, K, dual⟩
  exact ⟨l, fl, Conic.section_image (A := A) (B := B) R.ample R.over dim
    (IsPullback.of_hasPullback R.f h) rfl (charts s hs.1) s hs.1⟩

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] {p : ℕ}

/-- The §5 model alternative stated before choosing a splitting field. -/
@[expose] def ConicModel (h : RegularSurface k X) (p : ℕ) [ExpChar k p] : Prop :=
  let _ := h.integral
  ∃ B : Model k, Nonempty (X.functionField ≃ₐ[k] B.X.functionField) ∧
    (IsNormalScheme (pullback (B.X ↘ Spec (.of k)) (frobeniusBase k p)) ∨
      (0 ≤ B.square ∧ Nonempty (ConicRuling B)))

theorem ConicModel.smoothSplitting [ExpChar k p] {h : RegularSurface k X}
    (model : ConicModel h p) : SmoothSplittingModel h p := by
  have := h.integral
  obtain ⟨B, e, normal | ⟨nn, ⟨ruling⟩⟩⟩ := model
  · exact ⟨B, e, .inl normal⟩
  · exact ⟨B, e, .inr ⟨nn, ruling.splitting⟩⟩

end Surfaces.Red
