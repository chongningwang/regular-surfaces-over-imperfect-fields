/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.LocalBoundary
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Opens

/-! # Generating the first cohomology over an affine rectangle -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory

namespace Surfaces.Eff

universe u

namespace LocalBoundary

variable {X Y : Scheme.{u}}


open scoped TensorProduct
variable {k : Type u} [Field k]

private theorem tensor_span {R : Type u} [CommRing R] [Algebra k R]
    {V : Type u} [AddCommGroup V] [Module k V] {z : V} (h : ∀ t, ∃ c : k, c • z = t)
    (x : R ⊗[k] V) : ∃ r : R, r ⊗ₜ[k] z = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a t =>
    obtain ⟨c, rfl⟩ := h t
    exact ⟨c • a, TensorProduct.smul_tmul _ _ _⟩
  | add _ _ ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, TensorProduct.add_tmul _ _ _⟩

variable {F : Scheme.{u}} (f : Y ⟶ F) (g : Y ⟶ X) (a : F ⟶ Spec (.of k))
  [X.Over (Spec (.of k))] (sq : IsPullback f g a (X ↘ Spec (.of k)))

include sq in
theorem affine_span [CompactSpace X] [QuasiSeparatedSpace X] (U : F.Opens) (hu : IsAffineOpen U)
    (z : Cohomology (𝟙_ X.Modules) 1) (hz : ∀ t, ∃ c : k, c • z = t)
    (y : Cohomology (𝟙_ (f ⁻¹ᵁ U).toScheme.Modules) 1) :
    let W := f ⁻¹ᵁ U
    let p := W.ι ≫ g
    ∃ b : Γ(F, U), W.topIso.inv (f.app U b) •
      cohomologyMapLinear (pullbackObjUnitIso p).hom 1
        (p.cohomologyPullback (𝟙_ X.Modules) 1 z) = y := by
  intro W p
  let R := Γ(F, U)
  let t : Spec R ⟶ Spec (.of k) := hu.isoSpec.inv ≫ U.ι ≫ a
  let _ : Algebra k R := (Spec.preimage t).hom.toAlgebra
  let _ : W.toScheme.Over (Spec (.of R)) := ⟨W.toSpecΓ ≫ Spec.map (f.app U)⟩
  have sq' : IsPullback p (W.toScheme ↘ Spec (.of R)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
    change IsPullback p (W.toSpecΓ ≫ Spec.map (f.app U)) _ (Spec.map (Spec.preimage t))
    rw [Spec.map_preimage, Scheme.Opens.toSpecΓ_naturality]
    exact ((isPullback_morphismRestrict f U).paste_vert sq).flip.of_iso
      (Iso.refl _) (Iso.refl _) hu.isoSpec (Iso.refl _)
      (by simp [p, W]) (by simp [hu.isoSpec_hom]) (by simp) (by simp [t])
  let B := cohomologyBaseChangeLinearEquiv sq' (𝟙_ X.Modules) 1
  obtain ⟨x, hx⟩ := B.surjective (cohomologyMapLinear (pullbackObjUnitIso p).inv 1 y)
  obtain ⟨b, rfl⟩ := tensor_span hz x
  refine ⟨b, ?_⟩
  have e : baseRingToGlobalSections R W.toScheme b = W.topIso.inv (f.app U b) := by
    rw [baseRingToGlobalSections_apply]
    change (W.toSpecΓ ≫ Spec.map (f.app U)).appTop _ = _
    rw [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop, ← Category.assoc,
      Scheme.ΓSpecIso_naturality, Category.assoc]
    exact ConcreteCategory.congr_hom ((Scheme.ΓSpecIso R).inv_hom_id_assoc
      (f.app U ≫ W.topIso.inv)) b
  rw [show B _ = _ from cohomologyBaseChangeLinearEquiv_tmul sq' _ 1 b z,
    base_smul_cohomology, e] at hx
  rw [← LinearMap.map_smul, hx, ← LinearMap.comp_apply, ← cohomologyMapLinear_comp,
    Iso.inv_hom_id, cohomologyMapLinear_id]
  rfl

end LocalBoundary

end Surfaces.Eff
