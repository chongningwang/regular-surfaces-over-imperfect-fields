/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinarySpan
public import Surfaces.Eff.BinaryConstants
public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.MayerVietoris
public import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-! # Evaluating functions on an open affine chart
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules Opposite CategoryTheory.Limits
open scoped MonoidalCategory

noncomputable section

variable {k A B : Type u} [Field k] [CommRing A] [CommRing B] {X : Scheme.{u}}
  {U V : X.Opens}

namespace OpenSections

theorem top_le {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] (h : f.opensRange = U) :
    ⊤ ≤ f ⁻¹ᵁ U := by
  rw [← h, f.preimage_opensRange]

theorem app_iso (f : Spec (.of A) ⟶ X) [IsOpenImmersion f] (h : f.opensRange = U) :
    IsIso (f.appLE U ⊤ (top_le f h)) := by
  have e := f.image_top_eq_opensRange.trans h
  subst e
  rw [← f.appIso_hom']
  infer_instance

/-- Evaluate on the whole spectrum of the chart ring. -/
@[expose] def value (f : Spec (.of A) ⟶ X) [IsOpenImmersion f] (h : f.opensRange = U) :
    Γ(X, U) ≃+* A :=
  let _ := app_iso f h
  (asIso (f.appLE U ⊤ (top_le f h)) ≪≫ Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv

theorem value_apply (f : Spec (.of A) ⟶ X) [IsOpenImmersion f] (h : f.opensRange = U)
    (s : Γ(X, U)) :
    value f h s = (Scheme.ΓSpecIso (.of A)).hom (f.appLE U ⊤ (top_le f h) s) := rfl

theorem appLE_top {Y : Scheme.{u}} (f : Y ⟶ X) (e : ⊤ ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = f.appTop := f.appLE_eq_app

theorem value_res (f : Spec (.of A) ⟶ X) [IsOpenImmersion f] (h : f.opensRange = U)
    (g : Spec (.of B) ⟶ X) [IsOpenImmersion g] (e : g.opensRange = V)
    (r : A →+* B) (w : Spec.map (CommRingCat.ofHom r) ≫ f = g) (v : V ≤ U)
    (s : Γ(X, U)) :
    value g e (X.presheaf.map (homOfLE v).op s) = r (value f h s) := by
  rw [value_apply, ← CommRingCat.comp_apply (X.presheaf.map _), Scheme.Hom.map_appLE, value_apply]
  let t := Spec.map (CommRingCat.ofHom r)
  have comp : f.appLE U ⊤ (top_le f h) ≫ t.appTop =
      g.appLE U ⊤ ((top_le g e).trans (Scheme.Hom.preimage_mono _ v)) := by
    have c := t.appLE_comp_appLE f U ⊤ ⊤ (top_le f h) (by simp)
    erw [appLE_top t] at c
    subst w
    exact c
  rw [← comp, CommRingCat.comp_apply]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom r)) _

theorem value_top (f : Spec (.of A) ⟶ X) [IsOpenImmersion f] (h : f.opensRange = U)
    (s : Γ(X, ⊤)) :
    value f h (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) = chartValue f s := by
  rw [value_apply, ← CommRingCat.comp_apply (X.presheaf.map _), Scheme.Hom.map_appLE]
  rw [appLE_top]
  rfl

end OpenSections

end

end Surfaces.Eff
