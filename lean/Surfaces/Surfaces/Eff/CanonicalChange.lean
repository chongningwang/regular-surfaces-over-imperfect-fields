/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalUnique
public import Surfaces.Eff.NormalInputs
public import Surfaces.Eff.TraceExtension
public import Surfaces.Eff.TracePowers
public import Surfaces.Red.Intersection.Ample

/-! # Canonical duality commutes with arbitrary field extensions

Pull back a three-affine cover of the surface to obtain right exactness in
degree two. Negative powers of a single pulled-back ample bundle suffice to
test the extended trace. No regularity or reducedness is required upstairs.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

namespace TraceExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))]
  {g : Y ⟶ X} (sq : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
    (Spec.algebraMap k K))

private theorem vanish (h : RegularSurface k X) (g : Y ⟶ X) [IsAffineHom g]
    [Scheme.IsSeparated Y] (M : Y.Modules) [M.IsQuasicoherent] :
    Subsingleton (Cohomology M 3) := by
  have := h.integral
  obtain ⟨_, ⟨U, hu, rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint X)) isOpen_univ
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  obtain ⟨V, W, hv, hw, cov⟩ := h.two_more U
  refine subsingleton_cohomology_of_isAffineOpen_of_card_le M
    (s := (Finset.univ : Finset (Fin 3))) Finset.univ_nonempty
    ![g ⁻¹ᵁ U, g ⁻¹ᵁ V, g ⁻¹ᵁ W] ?_ ?_ 3 (by simp)
  · intro i _
    fin_cases i
    · exact hu.preimage g
    · exact hv.preimage g
    · exact hw.preimage g
  · rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} from rfl,
      Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton]
    change g ⁻¹ᵁ U ⊔ (g ⁻¹ᵁ V ⊔ g ⁻¹ᵁ W) = ⊤
    rw [← sup_assoc, ← Scheme.Hom.preimage_sup, ← Scheme.Hom.preimage_sup, cov,
      Scheme.Hom.preimage_top]

private theorem perfect_iso {R M N : Y.Modules} (t : Cohomology R 2 →ₗ[K] K)
    (e : N ≅ M) (perf : Function.Bijective
      (fun f : M ⟶ R ↦ t.comp (cohomologyMapBaseLinear K Y f 2))) :
    Function.Bijective (fun f : N ⟶ R ↦ t.comp (cohomologyMapBaseLinear K Y f 2)) := by
  have dual (φ : Module.Dual K (Cohomology M 2)) :
      (cohomologyBaseLinearEquivOfIso K e 2).dualMap φ =
        φ.comp (cohomologyMapBaseLinear K Y e.hom 2) := by
    ext x
    change φ (cohomologyBaseLinearEquivOfIso K e 2 x) = _
    rw [cohomologyBaseLinearEquivOfIso_apply, LinearMap.comp_apply]
  have bij := (Iso.homCongr e.symm (Iso.refl R)).bijective
  apply (Function.Bijective.of_comp_iff _ bij).mp
  simpa only [dual, Function.comp_def, Iso.homCongr_apply, Iso.symm_inv,
    Iso.refl_hom, Category.comp_id, cohomologyMapBaseLinear_comp, ← LinearMap.comp_assoc]
    using (cohomologyBaseLinearEquivOfIso K e 2).dualMap.bijective.comp perf

include sq in
theorem canonical (h : RegularSurface k X) {ω : InvertibleSheaf X} (can : IsCanonical k X ω) :
    IsCanonical K Y ((InvertibleSheaf.pullback g).obj ω) := by
  have := h.proper
  have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback sq h.proper
  have : IsAffineHom g := MorphismProperty.of_isPullback sq.flip inferInstance
  have := Scheme.IsSeparated.of_isSeparated (Y ↘ Spec (.of K))
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of K))
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨tr, ht⟩ := can
  obtain ⟨_, amp⟩ := h.ample
  obtain ⟨L, ι, fin, s, cov, aff⟩ := Ample.common amp
  let P := (InvertibleSheaf.pullback g).obj L
  refine of_powers (extend sq tr) P ?_ (fun n ↦ ?_) ?_
  · intro y
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (cov.ge (show g y ∈ ⊤ from trivial))
    have loc : ∃ t : Γ(P.obj, ⊤), P.obj.nonvanishingLocus t =
        g ⁻¹ᵁ L.obj.nonvanishingLocus (s i) :=
      ⟨g.pullbackSections L.obj ⊤ (s i), Ample.locus g L.obj (s i) (aff i)⟩
    obtain ⟨t, ht⟩ := loc
    exact ⟨t, ht.symm ▸ (show y ∈ g ⁻¹ᵁ L.obj.nonvanishingLocus (s i) from hi),
      ht.symm ▸ (aff i).preimage g⟩
  · have eq : mk (Ample.power P n).dual =
        mk ((InvertibleSheaf.pullback g).obj (Ample.power L n).dual) := by
      rw [← pullback_mk, ← inv_mk, ← inv_mk, Ample.power_mk, Ample.power_mk,
        pullback_inv, pullback_pow, pullback_mk]
    obtain ⟨e⟩ := mk_eq_mk_iff.mp eq
    exact perfect_iso _ e (perfect sq tr h ht (Ample.power L n).dual)
  · intro M N _ _ q _
    have : (ShortComplex.kernelSequence q).X₁.IsQuasicoherent := isQuasicoherent_kernel q
    have : Epi (ShortComplex.kernelSequence q).g := ‹Epi q›
    exact cohomologyMap_surjective (S := ShortComplex.kernelSequence q)
      (.mk' (ShortComplex.kernelSequence_exact q) inferInstance inferInstance) 2 3 rfl
      (vanish h g _)

end TraceExtension

/-- Base change of any canonical line on a regular surface over a field. -/
theorem canonicalBaseChange (k K : Type u) [Field k] [Field K] [Algebra k K] :
    CanonicalBaseChange k K := by
  intro X _ h ω can
  let _ := Extend.over k K X
  exact TraceExtension.canonical (Extend.square k K X) h can

end Surfaces.Eff
