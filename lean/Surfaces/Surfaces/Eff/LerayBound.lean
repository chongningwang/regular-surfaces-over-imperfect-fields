/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.EdgeVanishing
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic

/-! # The low degree Leray bound from vanishing upstairs -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Eff.ProperExcision

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

set_option backward.isDefEq.respectTransparency false in
/-- Resolve once and describe the first direct image by the cokernel on
the first two terms of the resulting short exact sequence. -/
theorem direct_image_presentation (M : X.Modules) :
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧ S.X₁ = M ∧
      S.X₂.presheaf.IsFlasque ∧
      Nonempty ((f.higherDirectImage 1).obj M ≅ cokernel ((pushforward f).map S.g)) := by
  let I := injectiveResolution M
  let A := I.cocomplex
  let d := A.d 0 1
  let e := A.d 1 2
  let g := kernel.lift e d (A.d_comp_d 0 1 2)
  let S := ShortComplex.mk (I.ι.f 0) g (by
    rw [← cancel_mono (kernel.ι e), Category.assoc, kernel.lift_ι, zero_comp]
    exact I.ι_f_zero_comp_complex_d)
  have ex : S.Exact := by
    let t : S ⟶ ShortComplex.mk _ _ I.ι_f_zero_comp_complex_d :=
      { τ₁ := 𝟙 _
        τ₂ := 𝟙 _
        τ₃ := kernel.ι e
        comm₂₃ := by simp [S, g, d, A] }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono t).mpr I.exact₀
  have : Epi g := (I.exact_succ 0).epi_kernelLift
  refine ⟨S, .mk' ex (show Mono (I.ι.f 0) by infer_instance) ‹Epi g›, rfl,
    isFlasque_of_injective (I.cocomplex.X 0), ⟨?_⟩⟩
  let F := pushforward f
  have : F.Additive := F.additive_of_preserves_binary_products
  let B := (F.mapHomologicalComplex _).obj A
  let T := ShortComplex.mk (F.map d) (F.map e)
    (by rw [← F.map_comp, show d ≫ e = 0 from A.d_comp_d .., F.map_zero])
  refine I.isoRightDerivedObj F 1 ≪≫ B.homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫
    T.homologyIsoCokernelLift ≪≫ (cokernel.mapIso (F.map g) _ (Iso.refl _)
      (PreservesKernel.iso F e) ?_).symm
  dsimp only [T, g, Iso.refl_hom]
  rw [Category.id_comp, ← cancel_mono (kernel.ι (F.map e)), Category.assoc,
    PreservesKernel.iso_hom, kernelComparison_comp_ι, ← F.map_comp, kernel.lift_ι,
    kernel.lift_ι]

variable {k : Type u} [Field k] [Y.Over (Spec (.of k))]

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing upstairs embeds the global sections of the first higher
direct image into the second cohomology of the ordinary direct image. -/
theorem leray_injection (M : X.Modules) (van : Subsingleton (Cohomology M 1)) :
    ∃ l : Cohomology ((f.higherDirectImage 1).obj M) 0 →ₗ[k]
        Cohomology ((pushforward f).obj M) 2, Function.Injective l := by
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
  have sur : Function.Surjective (cohomologyMap P.g 0) := by
    intro x
    obtain ⟨z, hz⟩ := (exact_cohomologyMap_cohomologyδ hs 0 1 rfl (edge f S.X₃ 0 x)).mp
      (Subsingleton.elim _ _)
    obtain ⟨w, hw⟩ := (edge_zero_bijective f S.X₂).surjective z
    refine ⟨w, (edge_zero_bijective f S.X₃).injective ?_⟩
    change edge f S.X₃ 0 (cohomologyMap ((pushforward f).map S.g) 0 w) = _
    rw [edge_natural, hw, hz]
  have inj : Function.Injective (cohomologyδ hu 0 1 rfl) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y, rfl⟩ := (exact_cohomologyMap_cohomologyδ hu 0 1 rfl x).mp hx
    obtain ⟨z, hz⟩ := sur y
    have zero : P.g ≫ U.g = 0 := by
      erw [← show cokernel.π P.f ≫ d = P.g from cokernel.π_desc _ _ _, Category.assoc,
        show d ≫ U.g = 0 from U.zero, comp_zero]
    erw [← hz, ← coe_cohomologyMapLinear, ← coe_cohomologyMapLinear,
      ← LinearMap.comp_apply, ← cohomologyMapLinear_comp, zero, cohomologyMapLinear_zero,
      LinearMap.zero_apply]
  have : T.X₂.presheaf.IsFlasque := isFlasque_pushforward f S.X₂
  have eq : F.map S.g = cokernel.π P.f ≫ d := (cokernel.π_desc _ _ _).symm
  let e := iso ≪≫ eqToIso (congrArg (fun g : P.X₂ ⟶ P.X₃ ↦ cokernel g) eq) ≪≫
    cokernelEpiComp d (cokernel.π P.f)
  let a := cohomologyBaseLinearEquivOfIso k e 0
  refine ⟨(cohomologyδBaseLinear k Y ht 1 2 rfl).comp
    ((cohomologyδBaseLinear k Y hu 0 1 rfl).comp a.toLinearMap), ?_⟩
  intro x y h
  change cohomologyδBaseLinear k Y ht 1 2 rfl (cohomologyδBaseLinear k Y hu 0 1 rfl (a x)) =
    cohomologyδBaseLinear k Y ht 1 2 rfl (cohomologyδBaseLinear k Y hu 0 1 rfl (a y)) at h
  erw [cohomologyδBaseLinear_apply, cohomologyδBaseLinear_apply, cohomologyδBaseLinear_apply,
    cohomologyδBaseLinear_apply] at h
  exact a.injective (inj (cohomologyδ_injective_of_isFlasque ht 0 h))

end Surfaces.Eff.ProperExcision
