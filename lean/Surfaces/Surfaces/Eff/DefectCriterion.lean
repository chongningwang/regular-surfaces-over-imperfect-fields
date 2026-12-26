/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.LerayBound
public import Surfaces.Eff.BlowupComparison
import all Surfaces.Eff.BlowupComparison
import all Surfaces.Eff.DirectImageEdge

/-! # Detecting zero defect using the degree-one edge map -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Eff.ProperExcision

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

set_option backward.isDefEq.respectTransparency false in
theorem defect_zero_of_edge (M : X.Modules) (sur : Function.Surjective (edge f M 1))
    (top : Subsingleton (Cohomology ((pushforward f).obj M) 2)) :
    Subsingleton Γ((f.higherDirectImage 1).obj M, ⊤) := by
  obtain ⟨S, hs, rfl, fl, ⟨iso⟩⟩ := direct_image_presentation f M
  let F := pushforward f
  have : F.Additive := F.additive_of_preserves_binary_products
  let P := S.map F
  obtain ⟨ex, mon⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mp
    inferInstance S hs
  let T := ShortComplex.cokernelSequence P.f
  have ht : T.ShortExact := .mk' (ShortComplex.cokernelSequence_exact _) mon inferInstance
  let d := cokernel.desc P.f P.g P.zero
  have : Mono d := ex.mono_cokernelDesc
  let U := ShortComplex.cokernelSequence d
  have hu : U.ShortExact := .mk' (ShortComplex.cokernelSequence_exact _) inferInstance inferInstance
  have : T.X₂.presheaf.IsFlasque := isFlasque_pushforward f S.X₂
  have eq : F.map S.g = cokernel.π P.f ≫ d := (cokernel.π_desc _ _ _).symm
  let e := iso ≪≫ eqToIso (congrArg (fun g : P.X₂ ⟶ P.X₃ ↦ cokernel g) eq) ≪≫
    cokernelEpiComp d (cokernel.π P.f)
  let a : T ⟶ P :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := d
      comm₁₂ := (Category.id_comp P.f).trans (Category.comp_id P.f).symm
      comm₂₃ := (Category.id_comp P.g).trans (cokernel.π_desc P.f P.g P.zero).symm }
  let a₀ : Γ((f.higherDirectImage 1).obj S.X₁, ⊤) ≃+ Cohomology U.X₃ 0 :=
    (cohomologyZeroEquiv _).symm.trans
      ((cohomologyFunctor _ 0).mapIso e).addCommGroupIsoToAddEquiv
  suffices Subsingleton (Cohomology U.X₃ 0) from a₀.toEquiv.subsingleton
  have : Subsingleton (Cohomology T.X₁ (0 + 2)) := top
  have z : Subsingleton (Cohomology U.X₁ 1) :=
    (cohomologyδ_injective_of_isFlasque ht 0).subsingleton
  suffices ∀ x : Cohomology U.X₃ 0, x = 0 from
    ⟨fun x y ↦ (this x).trans (this y).symm⟩
  intro x
  obtain ⟨y, rfl⟩ := (exact_cohomologyMap_cohomologyδ hu 0 1 rfl x).mp (z.elim _ _)
  change Cohomology P.X₃ 0 at y
  obtain ⟨w, hw⟩ := sur (cohomologyδ hs 0 1 rfl (edge f S.X₃ 0 y))
  obtain ⟨v, hv⟩ := cohomologyδ_surjective_of_isFlasque ht 0 1 rfl w
  have h := edge_delta f hs ht a 0 v
  change edge f S.X₁ 1 (cohomologyMap (𝟙 _) 1 _) =
    cohomologyδ hs 0 1 rfl (edge f S.X₃ 0 (cohomologyMap d 0 v)) at h
  have id (b : Cohomology P.X₁ 1) : cohomologyMap (𝟙 P.X₁) 1 b = b := by
    rw [← coe_cohomologyMapLinear, cohomologyMapLinear_id, LinearMap.id_apply]
  erw [id, hv, hw] at h
  have hz : cohomologyδ hs 0 1 rfl (edge f S.X₃ 0 (y - cohomologyMap d 0 v)) = 0 := by
    rw [map_sub, map_sub, sub_eq_zero]
    exact h
  obtain ⟨t, ht'⟩ := (exact_cohomologyMap_cohomologyδ hs 0 1 rfl _).mp hz
  obtain ⟨u, hu'⟩ := (edge_zero_bijective f S.X₂).surjective t
  have hy : cohomologyMap d 0 (cohomologyMap T.g 0 u) = y - cohomologyMap d 0 v := by
    apply (edge_zero_bijective f S.X₃).injective
    have comp : cohomologyMap d 0 (cohomologyMap T.g 0 u) =
        cohomologyMap (T.g ≫ d) 0 u := by
      simp only [← coe_cohomologyMapLinear, cohomologyMapLinear_comp, LinearMap.comp_apply]
      rfl
    erw [comp, show T.g ≫ d = (pushforward f).map S.g from cokernel.π_desc _ _ _,
      edge_natural, hu', ht']
  refine (exact_cohomologyMap_cohomologyMap hu 0 y).mpr ⟨cohomologyMap T.g 0 u + v, ?_⟩
  change cohomologyMap d 0 _ = _
  rw [map_add, hy, sub_add_cancel]

theorem defect_zero_of_rank (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [Y.Over (Spec (.of k))] [f.IsOver (Spec (.of k))] [IsContraction f]
    [FiniteDimensional k (Cohomology (unit Y) 1)]
    [FiniteDimensional k (Cohomology (unit X) 1)]
    (le : Module.finrank k (Cohomology (unit X) 1) ≤ Module.finrank k (Cohomology (unit Y) 1))
    (top : Subsingleton (Cohomology (unit Y) 2)) :
    Subsingleton Γ((f.higherDirectImage 1).obj (unit X), ⊤) := by
  let e := cohomologyBaseLinearEquivOfIso k (contractionUnitIso f) 1
  let l := (edgeLinear k f (unit X) 1).comp e.toLinearMap
  have inj : Function.Injective l := (edge_one f _).comp e.injective
  have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) le
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj
  apply defect_zero_of_edge
  · intro x
    obtain ⟨y, hy⟩ := sur x
    exact ⟨e y, hy⟩
  exact (cohomologyBaseLinearEquivOfIso k (contractionUnitIso f) 2).symm.toEquiv.subsingleton

end Surfaces.Eff.ProperExcision
