/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DirectImageEdge

/-! # A local first-cohomology criterion for injectivity in degree two -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Eff.ProperExcision

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

private theorem left_exact {S : ShortComplex X.Modules} (h : S.ShortExact) :
    (S.map (pushforward f)).Exact ∧ Mono ((pushforward f).map S.f) := by
  have : (pushforward f).Additive := (pushforward f).additive_of_preserves_binary_products
  exact (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (pushforward f)).mp inferInstance S h

private theorem map_id (M : Y.Modules) (n : ℕ) (x : Cohomology M n) :
    cohomologyMap (𝟙 M) n x = x := by
  rw [← coe_cohomologyMapLinear, cohomologyMapLinear_id, LinearMap.id_apply]

private theorem map_comp_apply {M N P : Y.Modules} (a : M ⟶ N) (b : N ⟶ P)
    (x : Cohomology M 0) :
    cohomologyMap (a ≫ b) 0 x = cohomologyMap b 0 (cohomologyMap a 0 x) := by
  simp only [← coe_cohomologyMapLinear, cohomologyMapLinear_comp, LinearMap.comp_apply]

/-- The edge map in degree one is always injective. -/
theorem edge_one (M : X.Modules) : Function.Injective (edge f M 1) := by
  let S := ShortComplex.cokernelSequence (Injective.ι M)
  have hs : S.ShortExact :=
    .mk' (ShortComplex.cokernelSequence_exact _) inferInstance inferInstance
  let P := S.map (pushforward f)
  obtain ⟨ex, mon⟩ := left_exact f hs
  let T := ShortComplex.cokernelSequence P.f
  have ht : T.ShortExact :=
    .mk' (ShortComplex.cokernelSequence_exact _) mon inferInstance
  let d := cokernel.desc P.f P.g P.zero
  have : Mono d := ex.mono_cokernelDesc
  let a : T ⟶ P :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := d
      comm₁₂ := (Category.id_comp P.f).trans (Category.comp_id P.f).symm
      comm₂₃ := (Category.id_comp P.g).trans (cokernel.π_desc P.f P.g P.zero).symm }
  have : T.X₂.presheaf.IsFlasque :=
    isFlasque_pushforward f (Injective.under M)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, hy⟩ := cohomologyδ_surjective_of_isFlasque ht 0 1 rfl x
  have h := edge_delta f hs ht a 0 y
  change edge f M 1 (cohomologyMap (𝟙 _) 1 _) =
    cohomologyδ hs 0 1 rfl (edge f S.X₃ 0 (cohomologyMap d 0 y)) at h
  erw [map_id, hy, hx] at h
  obtain ⟨z, hz⟩ := (exact_cohomologyMap_cohomologyδ hs 0 1 rfl _).mp h.symm
  obtain ⟨w, hw⟩ := (edge_zero_bijective f S.X₂).surjective z
  have eq : cohomologyMap T.g 0 w = y := by
    apply cohomologyMap_injective d
    apply (edge_zero_bijective f S.X₃).injective
    erw [← map_comp_apply, show T.g ≫ d = (pushforward f).map S.g from cokernel.π_desc _ _ _,
      edge_natural, hw, hz]
  exact hy.symm.trans ((exact_cohomologyMap_cohomologyδ ht 0 1 rfl y).mpr ⟨w, eq⟩)

/-- Vanishing of first cohomology on inverse images of affine opens
suffices for injectivity of the degree-two edge map. -/
theorem edge_of_vanishing (M : X.Modules)
    (van : ∀ U : Y.Opens, IsAffineOpen U → Subsingleton (cohomologyOn M 1 (f ⁻¹ᵁ U))) :
    Function.Injective (edge f M 2) := by
  let S := ShortComplex.cokernelSequence (Injective.ι M)
  have hs : S.ShortExact :=
    .mk' (ShortComplex.cokernelSequence_exact _) inferInstance inferInstance
  let P := S.map (pushforward f)
  obtain ⟨ex, mon⟩ := left_exact f hs
  have epi : Epi ((pushforward f).map S.g) := by
    apply Hom.epi_of_surjective_on_affineOpens
    intro U hu
    rw [pushforward_map_app]
    exact CategoryTheory.Sheaf.H'.g_hom_app_surjective (shortExact_map_toSheaf hs)
      (f ⁻¹ᵁ U) (van U hu)
  have hp : P.ShortExact := .mk' ex mon epi
  have : S.X₂.presheaf.IsFlasque := isFlasque_of_injective (Injective.under M)
  have : P.X₂.presheaf.IsFlasque := isFlasque_pushforward f S.X₂
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, hy⟩ := cohomologyδ_surjective_of_isFlasque hp 1 2 rfl x
  have h := edge_delta f hs hp (𝟙 P) 1 y
  change edge f M 2 (cohomologyMap (𝟙 _) 2 _) =
    cohomologyδ hs 1 2 rfl (edge f S.X₃ 1 (cohomologyMap (𝟙 _) 1 y)) at h
  erw [map_id, map_id, hy, hx] at h
  have zero := cohomologyδ_injective_of_isFlasque hs 0 (h.symm.trans (map_zero _).symm)
  have zy := edge_one f S.X₃ (zero.trans (map_zero _).symm)
  rw [← hy, zy, map_zero]
  rfl

end Surfaces.Eff.ProperExcision
