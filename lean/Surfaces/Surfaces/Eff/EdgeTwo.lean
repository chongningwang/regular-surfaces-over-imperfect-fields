/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowupCohomology
public import Surfaces.Eff.ExceptionalSupport
import all Surfaces.Eff.DirectImageEdge

/-! # Surjectivity on second cohomology across a modification -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Eff.ProperExcision

universe u

variable {X Y : Scheme.{u}} {U : Y.Opens}

theorem surjective_two {M N : Y.Modules} (f : M ⟶ N)
    (iso : IsIso ((restrictFunctor U.ι).map f))
    (closed : ∀ S : Set Y, S ⊆ (U : Set Y)ᶜ → IsClosed S) :
    Function.Surjective (cohomologyMap f 2) := by
  let p := Abelian.factorThruImage f
  let i := Abelian.image.ι f
  let R := restrictFunctor U.ι
  have fac : R.map p ≫ R.map i = R.map f := by rw [← R.map_comp, Abelian.image.fac]
  have : Mono (R.map p) := mono_of_mono_fac fac
  have : Epi (R.map i) := epi_of_epi_fac fac
  have kzero : IsZero ((kernel p).restrict U.ι) :=
    (isZero_kernel_of_mono (R.map p)).of_iso (PreservesKernel.iso R p)
  have czero : IsZero ((cokernel i).restrict U.ι) :=
    (isZero_cokernel_of_epi (R.map i)).of_iso (PreservesCokernel.iso R i)
  have := flasque kzero closed
  have := flasque czero closed
  have a : (ShortComplex.kernelSequence p).ShortExact :=
    .mk' (ShortComplex.kernelSequence_exact _) inferInstance inferInstance
  have b : (ShortComplex.cokernelSequence i).ShortExact :=
    .mk' (ShortComplex.cokernelSequence_exact _) inferInstance inferInstance
  intro x
  have z : Subsingleton (Cohomology (ShortComplex.cokernelSequence i).X₃ 2) :=
    subsingleton_cohomology_succ_of_isFlasque (cokernel i) 1
  obtain ⟨y, hy⟩ := (exact_cohomologyMap_cohomologyMap b 2 x).mp (z.elim _ _)
  obtain ⟨w, hw⟩ := cohomologyMap_surjective a 2 3 rfl
    (subsingleton_cohomology_succ_of_isFlasque (kernel p) 2) y
  refine ⟨w, ?_⟩
  change cohomologyMap p 2 w = y at hw
  change cohomologyMap i 2 y = x at hy
  rw [← hy, ← hw]
  symm
  change Cohomology M 2 at w
  erw [← coe_cohomologyMapLinear i, ← coe_cohomologyMapLinear p,
    ← LinearMap.comp_apply,
    ← cohomologyMapLinear_comp, Abelian.image.fac, coe_cohomologyMapLinear]

theorem restrict_subsingleton (M : X.Modules) (V : X.Opens) (n : ℕ) :
    Subsingleton (cohomologyOn M n V) ↔ Subsingleton (Cohomology (M.restrict V.ι) n) := by
  have e := cohomologyOnOpensRangeIso V.ι M n
  rw [Scheme.Opens.opensRange_ι] at e
  exact e.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

theorem edge_two_surjective (f : X ⟶ Y) (M : X.Modules)
    {ι : Type*} {B : ι → Y.Opens} (basis : TopologicalSpace.Opens.IsBasis (Set.range B))
    (van : ∀ i, Subsingleton (cohomologyOn M 1 (f ⁻¹ᵁ B i)))
    (top : ∀ i, Subsingleton (cohomologyOn M 2 (f ⁻¹ᵁ B i))) :
    Function.Surjective (edge f M 2) := by
  let S := ShortComplex.cokernelSequence (Injective.ι M)
  have hs : S.ShortExact :=
    .mk' (ShortComplex.cokernelSequence_exact _) inferInstance inferInstance
  have : (pushforward f).Additive := (pushforward f).additive_of_preserves_binary_products
  obtain ⟨ex, mon⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (pushforward f)).mp inferInstance S hs
  let P := S.map (pushforward f)
  have epi : Epi ((pushforward f).map S.g) := by
    apply Hom.epi_of_surjective_app_of_isBasis _ basis
    intro i
    rw [pushforward_map_app]
    exact CategoryTheory.Sheaf.H'.g_hom_app_surjective (shortExact_map_toSheaf hs)
      (f ⁻¹ᵁ B i) (van i)
  have hp : P.ShortExact := .mk' ex mon epi
  have : S.X₂.presheaf.IsFlasque := isFlasque_of_injective (Injective.under M)
  have van' (i) : Subsingleton (cohomologyOn S.X₃ 1 (f ⁻¹ᵁ B i)) := by
    let V := f ⁻¹ᵁ B i
    have ht := hs.map_of_exact (restrictFunctor V.ι)
    apply (restrict_subsingleton _ _ _).mpr
    have empty := (restrict_subsingleton S.X₂ V 1).mp
      (subsingleton_cohomologyOn_succ_of_isFlasque S.X₂ 0 V)
    have sur := cohomologyMap_surjective ht 1 2 rfl
      ((restrict_subsingleton M V 2).mp (top i))
    exact @Function.Surjective.subsingleton _ _ _ empty sur
  intro x
  obtain ⟨y, rfl⟩ := cohomologyδ_surjective_of_isFlasque hs 1 2 rfl x
  obtain ⟨z, rfl⟩ := edge_one_surjective f S.X₃ basis van' y
  refine ⟨_, (edge_delta f hs hp (𝟙 P) 1 z).trans ?_⟩
  change cohomologyδ hs 1 2 rfl (edge f S.X₃ 1 (cohomologyMap (𝟙 _) 1 z)) = _
  rw [← coe_cohomologyMapLinear, cohomologyMapLinear_id, LinearMap.id_apply]

theorem pullback_of_edge_surjective (f : X ⟶ Y) (M : Y.Modules)
    (h : Function.Surjective (edge f ((Scheme.Modules.pullback f).obj M) 2))
    (closed : ∀ S : Set Y, S ⊆ (f.isoLocus : Set Y)ᶜ → IsClosed S) :
    Function.Surjective (f.cohomologyPullback M 2) := by
  let adj := pullbackPushforwardAdjunction f
  let b := adj.unit.app M
  have sur : Function.Surjective (cohomologyMap b 2) := by
    apply surjective_two _ _ closed
    apply isIso_restrictFunctor_map_of_isIso_app
    intro V hv
    have := f.le_isoLocus_iff.mp hv
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have eq := Surfaces.Red.Modification.bijective_sections f M V
    simpa only [b, adj, Function.Bijective, Function.Injective, Function.Surjective,
      Scheme.Hom.pullbackSections_apply] using! eq
  intro x
  obtain ⟨y, rfl⟩ := h x
  obtain ⟨z, rfl⟩ := sur y
  refine ⟨z, ?_⟩
  rw [edge, AddMonoidHom.comp_apply, f.cohomologyPullback_cohomologyMap]
  symm
  erw [← coe_cohomologyMapLinear, ← coe_cohomologyMapLinear, ← LinearMap.comp_apply,
    ← cohomologyMapLinear_comp, adj.left_triangle_components M, cohomologyMapLinear_id,
    LinearMap.id_apply]

end Surfaces.Eff.ProperExcision
