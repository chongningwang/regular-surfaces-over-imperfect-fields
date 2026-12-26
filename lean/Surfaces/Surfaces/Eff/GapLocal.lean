/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.GapFunction

/-! # Stability of the two charts and the weight on every open -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff

universe u


open SpecPoint OpenSections

variable {k : Type u} [Field k] {T X Y : Over (Spec (.of k))}


namespace Binary.Scaling

variable {D : Binary k} {n : ℕ} (w : D.Scaling n)
  (s : T ⟶ Mu.group k n) (x : T ⟶ D.obj)

private theorem chart_le (i : Fin 2) :
    x.left ⁻¹ᵁ (D.ι i).opensRange ≤ (w.action.act s x).left ⁻¹ᵁ (D.ι i).opensRange := by
  let U := x.left ⁻¹ᵁ (D.ι i).opensRange
  let R := Over.mk (U.ι ≫ T.hom)
  let a : R ⟶ T := Over.homMk U.ι rfl
  have : IsOpenImmersion (D.incl i).left := inferInstanceAs (IsOpenImmersion (D.ι i))
  obtain ⟨b, hb⟩ := through_open (D.incl i) (a ≫ x) U.ι_preimage_self.ge
  have e := w.action.natural a s x
  rw [← hb, w.on_chart] at e
  intro p hp
  let t : R.left := (⟨p, hp⟩ : U)
  exact ⟨((w.chart i).act (a ≫ s) b).left t,
    congrArg (fun f : R ⟶ D.obj ↦ f.left t) e.symm⟩

theorem chart_stable (i : Fin 2) :
    (w.action.act s x).left ⁻¹ᵁ (D.ι i).opensRange = x.left ⁻¹ᵁ (D.ι i).opensRange := by
  refine le_antisymm ?_ (w.chart_le s x i)
  simpa only [← w.action.mul, inv_mul_cancel, w.action.one] using
    w.chart_le s⁻¹ (w.action.act s x) i

theorem gap_local (W : T.left.Opens)
    (hx : W ≤ x.left ⁻¹ᵁ D.both) (hy : W ≤ (w.action.act s x).left ⁻¹ᵁ D.both) :
    (w.action.act s x).left.appLE D.both W hy D.gapFunction =
      T.left.presheaf.map W.leTop.op ((Mu.value s)⁻¹).val *
        x.left.appLE D.both W hx D.gapFunction := by
  let R := Over.mk (W.ι ≫ T.hom)
  let a : R ⟶ T := Over.homMk W.ι rfl
  have l := W.ι_preimage_self.ge
  have h₁ : ⊤ ≤ (a ≫ x).left ⁻¹ᵁ D.both := l.trans (W.ι.preimage_mono hx)
  have eq' := fun h ↦ w.gap_action (a ≫ s) (a ≫ x) h₁ h
  rw [← w.action.natural] at eq'
  have eq := eq' (l.trans (W.ι.preimage_mono hy))
  have u : ((Mu.value (a ≫ s))⁻¹).val = W.ι.appTop ((Mu.value s)⁻¹).val := by
    unfold Mu.value
    rw [Over.comp_left, unitMap_comp, ← map_inv]
    rfl
  apply (ConcreteCategory.bijective_of_isIso (W.ι.appLE W ⊤ l)).injective
  erw [map_mul, ← CommRingCat.comp_apply (T.left.presheaf.map W.leTop.op),
    Scheme.Hom.map_appLE, appLE_top,
    ← CommRingCat.comp_apply ((w.action.act s x).left.appLE D.both W hy),
    Scheme.Hom.appLE_comp_appLE, ← CommRingCat.comp_apply (x.left.appLE D.both W hx),
    Scheme.Hom.appLE_comp_appLE]
  rw [u] at eq
  exact eq

end Binary.Scaling

end Surfaces.Eff
