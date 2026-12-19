/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Surfaces.Red.Models.Contractions.FiberDescent
public import Surfaces.Red.Models.Contractions.PullbackRuling

/-! # From a projective line bundle with a section to the canonical twist -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface

universe u

/-- Zariski local triviality with fiber the projective line. The cartesian
square identifies the restriction with the product over the ground field. -/
@[expose] def IsProjectiveLineBundle (k : Type u) [Field k] {X B : Scheme.{u}}
    [B.Over (Spec (.of k))] (g : X ⟶ B) : Prop :=
  ∀ b : B, ∃ U : B.Opens, b ∈ U ∧ ∃ q : (g ⁻¹ᵁ U).toScheme ⟶ projectiveLine k,
    IsPullback q (g ∣_ U) (projectiveLine k ↘ Spec (.of k)) (U.ι ≫ B ↘ Spec (.of k))

variable {k : Type u} [Field k] {X B : Scheme.{u}} [B.Over (Spec (.of k))] {g : X ⟶ B}

theorem IsProjectiveLineBundle.smooth (bundle : IsProjectiveLineBundle k g) : Smooth g := by
  choose U mem q sq using bundle
  have cov : ⨆ b, U b = ⊤ := by
    exact eq_top_iff.mpr fun b _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨b, mem b⟩
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @Smooth.{u} (Q := RingHom.Smooth)
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @Smooth) U cov]
  exact fun b ↦ MorphismProperty.of_isPullback (P := @Smooth) (sq b)
    (SmoothOfRelativeDimension.smooth 1 _)

/-- Base change of a trivialization at a closed point identifies the entire
scheme fiber with the projective line over the residue field. -/
theorem IsProjectiveLineBundle.fibers (bundle : IsProjectiveLineBundle k g) :
    ProjectiveLineFibers g := by
  intro b _
  obtain ⟨U, mem, q, sq⟩ := bundle b
  have incl : Set.range (B.fromSpecResidueField b) ⊆ Set.range U.ι := by
    rw [Scheme.range_fromSpecResidueField, U.range_ι]
    exact Set.singleton_subset_iff.mpr mem
  let j := IsOpenImmersion.lift U.ι (B.fromSpecResidueField b) incl
  have fac : j ≫ U.ι = B.fromSpecResidueField b := IsOpenImmersion.lift_fac _ _ _
  let F := ↥(B.residueField b)
  let π := projectiveLine F ↘ Spec (.of F)
  let r := projectiveLine.baseChangeProjection k F
  have outer : IsPullback r π (projectiveLine k ↘ Spec (.of k))
      (j ≫ U.ι ≫ B ↘ Spec (.of k)) := by
    rw [← Category.assoc, fac, B.fromSpecResidueField_comp_over k b]
    exact projectiveLine.isPullback_baseChangeProjection k F
  have comm : r ≫ (projectiveLine k ↘ Spec (.of k)) = (π ≫ j) ≫ U.ι ≫ B ↘ Spec (.of k) := by
    rw [Category.assoc, outer.w]
  let a := sq.lift r (π ≫ j) comm
  have left : IsPullback a π (g ∣_ U) j := by
    refine IsPullback.of_right ?_ (sq.lift_snd ..) sq
    rw [show a ≫ q = r from sq.lift_fst ..]
    exact outer
  refine ⟨a ≫ (g ⁻¹ᵁ U).ι, ?_⟩
  rw [← fac]
  exact left.paste_horiz (isPullback_morphismRestrict g U).flip

variable {A : Model k} {p : ℕ}

/-- A projective line bundle over the section, defined over the original field. -/
structure ProjectiveLineRuling (A : Model k) where
  S : CodimensionOnePoint A.X
  g : A.X ⟶ (prime S).subscheme
  section_eq : (prime S).subschemeι ≫ g = 𝟙 _
  over : g ≫ (prime S).subschemeι ≫ (A.X ↘ Spec (.of k)) = A.X ↘ Spec (.of k)
  bundle : let _ := curveOver k S
           IsProjectiveLineBundle k g

/-- Both smoothness and the pullback identity follow from the bundle charts. -/
theorem ProjectiveLineRuling.pullback (R : ProjectiveLineRuling A) :
    Nonempty (PullbackRuling A) := by
  let _ := curveOver k R.S
  have := A.regular.prime_curve R.S
  have := A.regular.proper
  have bundle : IsProjectiveLineBundle k R.g := R.bundle
  have := A.section_regular R.S R.g R.section_eq bundle.smooth
  have : IsProper (R.g ≫ (prime R.S).subschemeι ≫ (A.X ↘ Spec (.of k))) := by
    rw [R.over]
    exact A.regular.proper
  have := IsProper.of_comp R.g ((prime R.S).subschemeι ≫ (A.X ↘ Spec (.of k)))
  obtain ⟨L, twist⟩ := bundle.fibers.canonical_twist A.regular R.over A.serre R.S
    (by rw [R.section_eq]; infer_instance)
  exact ⟨⟨R.S, R.g, R.section_eq, bundle.smooth, R.over, L, twist⟩⟩

variable [X.Over (Spec (.of k))]

/-- The ground-field model alternative for split projective line rulings. -/
@[expose] def ProjectiveLineModel (h : RegularSurface k X) (p : ℕ) [ExpChar k p] : Prop :=
  let _ := h.integral
  ∃ B : Model k, Nonempty (X.functionField ≃ₐ[k] B.X.functionField) ∧
    (IsNormalScheme (Limits.pullback (B.X ↘ Spec (.of k)) (frobeniusBase k p)) ∨
      (0 ≤ B.square ∧ Nonempty (ProjectiveLineRuling B)))

theorem ProjectiveLineModel.ruling [ExpChar k p] {h : RegularSurface k X}
    (model : ProjectiveLineModel h p) : RulingModel h p := by
  have := h.integral
  obtain ⟨B, e, alt⟩ := model
  refine ⟨B, e, alt.imp_right ?_⟩
  rintro ⟨nn, ⟨R⟩⟩
  exact ⟨nn, R.pullback⟩

end Surfaces.Red
