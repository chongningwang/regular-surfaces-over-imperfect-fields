/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.IsolatedSections
public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base

/-! # Restricting sections to a neighborhood of their support -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules

namespace Surfaces.Eff

universe u

variable {Y : Scheme.{u}} (M : Y.Modules) (U V : Y.Opens)

theorem sections_near_support (cover : U ⊔ V = ⊤) (zero : Limits.IsZero (M.restrict V.ι)) :
    Function.Bijective (((restrictAdjunction U.ι).unit.app M).app ⊤) := by
  let g := (restrictAdjunction U.ι).unit.app M
  let N := M.restrict U.ι
  let P := (pushforward U.ι).obj N
  have : IsIso (g.app U) := isIso_restrictAdjunction_unit_app_app U.ι M
    (by rw [Scheme.Opens.opensRange_ι])
  have : IsIso (P.presheaf.map U.leTop.op) := by
    let i : U.ι ⁻¹ᵁ U ⟶ U.ι ⁻¹ᵁ ⊤ := homOfLE (U.ι.preimage_mono le_top)
    have : IsIso i := by
      have e : U.ι ⁻¹ᵁ U = U.ι ⁻¹ᵁ ⊤ := U.ι_preimage_self
      rw [show i = eqToHom e from Subsingleton.elim _ _]
      infer_instance
    exact inferInstanceAs (IsIso (N.presheaf.map i.op))
  have nat (x : Γ(M, ⊤)) : P.presheaf.map U.leTop.op (g.app ⊤ x) =
      g.app U (M.presheaf.map U.leTop.op x) :=
    (PresheafOfModules.naturality_apply g.val U.leTop.op x).symm
  constructor
  · intro x y e
    apply mayerVietorisSectionsRestrictionLinear_injective M U V cover
    rw [mayerVietorisSectionsRestrictionLinear_apply, mayerVietorisSectionsRestrictionLinear_apply]
    apply Prod.ext
    · apply (ConcreteCategory.bijective_of_isIso (g.app U)).injective
      exact (nat x).symm.trans ((congrArg (P.presheaf.map U.leTop.op) e).trans (nat y))
    exact (zero_sections_below zero le_rfl).elim _ _
  · intro y
    obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (g.app U)).surjective
      (P.presheaf.map U.leTop.op y)
    obtain ⟨z, hz⟩ := (exact_mayerVietorisSectionsRestrictionLinear M U V cover (x, 0)).mp
      ((zero_sections_below zero inf_le_right).elim _ _)
    rw [mayerVietorisSectionsRestrictionLinear_apply] at hz
    refine ⟨z, (ConcreteCategory.bijective_of_isIso (P.presheaf.map U.leTop.op)).injective ?_⟩
    exact (nat z).trans ((congrArg (g.app U) (congrArg Prod.fst hz)).trans hx)

theorem restrict_near_support (k : Type u) [Field k] [Y.Over (Spec (.of k))]
    [U.toScheme.Over (Spec (.of k))] [U.ι.IsOver (Spec (.of k))]
    (cover : U ⊔ V = ⊤) (zero : Limits.IsZero (M.restrict V.ι)) :
    Nonempty (Γ(M, ⊤) ≃ₗ[k] Γ(M.restrict U.ι, ⊤)) := by
  let N := M.restrict U.ι
  let g : M ⟶ (pushforward U.ι).obj N := (restrictAdjunction U.ι).unit.app M
  let l : Γ(M, ⊤) →ₗ[k] Γ(N, ⊤) :=
    { toFun := fun x ↦ g.app ⊤ x
      map_add' := fun x y ↦ (g.app ⊤).hom.map_add x y
      map_smul' := by
        intro r x
        change g.app ⊤ (r • x) = r • (show Γ(N, ⊤) from g.app ⊤ x)
        erw [base_smul_globalSections, Hom.app_smul, base_smul_globalSections]
        have eq : U.ι.appTop (baseRingToGlobalSections k Y r) =
            baseRingToGlobalSections k U.toScheme r := by
          rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply,
            ← HomIsOver.comp_over (f := U.ι) (S := Spec (.of k)),
            Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
        rw [← eq]
        rfl }
  exact ⟨LinearEquiv.ofBijective l (sections_near_support M U V cover zero)⟩

end Surfaces.Eff
