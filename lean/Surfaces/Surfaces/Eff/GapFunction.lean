/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.DiagonalBoundary

/-! # The gap function on arbitrary test schemes -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff

universe u


open SpecPoint OpenSections

variable {k : Type u} [Field k] {T X Y : Over (Spec (.of k))}

theorem through_open (j : X ⟶ Y) [IsOpenImmersion j.left] (x : T ⟶ Y)
    (h : ⊤ ≤ x.left ⁻¹ᵁ j.left.opensRange) : ∃ y : T ⟶ X, y ≫ j = x := by
  have sub : Set.range x.left ⊆ Set.range j.left := by
    rintro _ ⟨p, rfl⟩
    exact h (show p ∈ (⊤ : T.left.Opens) from trivial)
  let y := IsOpenImmersion.lift j.left x.left sub
  have e : y ≫ j.left = x.left := IsOpenImmersion.lift_fac _ _ _
  exact ⟨Over.homMk y (by rw [← Over.w j, ← Category.assoc, e, Over.w]),
    Over.OverMorphism.ext e⟩

namespace Binary

variable {D : Binary k} {n : ℕ}

abbrev both (D : Binary k) := (D.ι 0).opensRange ⊓ (D.ι 1).opensRange

def gapFunction (D : Binary k) : Γ(D.curve, D.both) :=
  (value (D.j 0 ≫ D.ι 0) D.overlap_range).symm D.generator

attribute [local instance] SpecPoint.algebra

theorem gap_apply (z : T ⟶ SpecOver k D.Overlap)
    (h : ⊤ ≤ (z.left ≫ D.j 0 ≫ D.ι 0) ⁻¹ᵁ D.both) :
    (z.left ≫ D.j 0 ≫ D.ι 0).appLE D.both ⊤ h D.gapFunction = coords z D.generator := by
  let j := D.j 0 ≫ D.ι 0
  have e : value j D.overlap_range D.gapFunction = D.generator :=
    RingEquiv.apply_symm_apply _ _
  rw [value_apply] at e
  erw [← Scheme.Hom.appLE_comp_appLE z.left j D.both ⊤ ⊤ (top_le j D.overlap_range) le_rfl,
    appLE_top, CommRingCat.comp_apply]
  change _ = z.left.appTop ((Scheme.ΓSpecIso (.of D.Overlap)).inv D.generator)
  erw [← e, ← CommRingCat.comp_apply (Scheme.ΓSpecIso (.of D.Overlap)).hom
    (Scheme.ΓSpecIso (.of D.Overlap)).inv, Iso.hom_inv_id]
  rfl

theorem Scaling.gap_action (w : D.Scaling n) (s : T ⟶ Mu.group k n) (x : T ⟶ D.obj)
    (hx : ⊤ ≤ x.left ⁻¹ᵁ D.both) (hy : ⊤ ≤ (w.action.act s x).left ⁻¹ᵁ D.both) :
    (w.action.act s x).left.appLE D.both ⊤ hy D.gapFunction =
      ((Mu.value s)⁻¹).val * x.left.appLE D.both ⊤ hx D.gapFunction := by
  let j := specMap (D.inc 0) ≫ D.incl 0
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (D.j 0 ≫ D.ι 0))
  have hj : j.left.opensRange = D.both := D.overlap_range
  obtain ⟨z, rfl⟩ := through_open j x (by rw [hj]; exact hx)
  obtain ⟨g, hg, he⟩ := w.gap_transition _ (Mu.pow s) (coords z)
  have eq : w.action.act s (z ≫ j) = ofCoords g ≫ j := by
    unfold j
    rw [← Category.assoc, w.on_chart, ← Category.assoc]
    apply congrArg (· ≫ D.incl 0)
    apply SpecPoint.ext
    rw [post, coords_ofCoords, hg]
    change coords (ofCoords _) = _
    rw [coords_ofCoords, post]
  have val : w.gap (Mu.value s) = (Mu.value s)⁻¹ := by
    rw [← inv_inj, w.gap_inv _ (Mu.pow s), inv_inv, w.determinant]
  have eq' := congrArg Over.Hom.left eq
  have hyp : ⊤ ≤ (ofCoords g ≫ j).left ⁻¹ᵁ D.both := by rw [← eq]; exact hy
  refine Eq.trans (b := (ofCoords g ≫ j).left.appLE D.both ⊤ hyp D.gapFunction) ?_ ?_
  · congr 3
  · erw [gap_apply (ofCoords g) hyp, gap_apply z hx, coords_ofCoords, he, val]

end Binary

end Surfaces.Eff
