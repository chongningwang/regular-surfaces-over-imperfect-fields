/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalExists
public import Surfaces.Eff.RankOneIdeal
public import Surfaces.Eff.ProductVanishing

/-! # Dualizing sheaves on singular normal projective surfaces -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open Surfaces.Red Surfaces.Eff.FiniteDuality TauCeti.SymmetricAlgebra

namespace Surfaces.Eff.CanonicalExistence

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  [IsProper (Y ↘ Spec (.of k))]

theorem finite_plane_map (amp : HasAmpleLine Y) (dim : topologicalKrullDim Y = 2) :
    ∃ f : Y ⟶ plane k, f.IsOver (Spec (.of k)) ∧ IsFinite f := by
  obtain ⟨J, fin, g, _, hg⟩ := amp.finite_map (k := k)
  obtain ⟨P, s, cov, aff⟩ := three_sections_of_dim g dim
  obtain ⟨R⟩ := Coordinates.ratios P (fun i : Index.{u} ↦ s i.down)
  obtain ⟨f, over, affine⟩ := R.to_space (k := k)
    (by simpa only [iSup_ulift] using cov) (fun i ↦ aff i.down)
  have : IsProper (Coordinates.space k Index.{u} ↘ Spec (.of k)) := by
    rw [over_eq_projToSpec]
    infer_instance
  have : IsProper (f ≫ Coordinates.space k Index.{u} ↘ Spec (.of k)) := by
    rw [HomIsOver.comp_over]
    infer_instance
  exact ⟨f, over, IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨IsProper.of_comp f (Coordinates.space k Index.{u} ↘ Spec (.of k)), affine⟩⟩

theorem surface_dualizing (amp : HasAmpleLine Y) (dim : topologicalKrullDim Y = 2) :
    ∃ M : Y.Modules, M.IsFinitePresentation ∧ DualizingAt k Y 2 M := by
  obtain ⟨f, _, _⟩ := finite_plane_map (k := k) amp dim
  have := Scheme.IsSeparated.of_isSeparated (Y ↘ Spec (.of k))
  exact ⟨dual f (omega k) (atlas k), dual_fp _ _ _, dualizing f (atlas k) (plane_dualizing k)⟩

variable [IsIntegral Y] [IsNormalScheme Y]

theorem dual_chart (dim : topologicalKrullDim Y = 2) (f : Y ⟶ plane k) [IsFinite f]
    (i : Index.{u}) :
    let U := patch k i
    let V := f ⁻¹ᵁ U
    let N := (ModuleCat.coextendScalars (f.app U).hom).obj ((sectionsFunctor U).obj (omega k))
    Module.IsReflexive Γ(Y, V) N ∧ Module.finrank Γ(Y, V) N = 1 := by
  intro U V N
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  have := plane_proper k
  have := isNoetherian_of_finiteType (plane k ↘ Spec (.of k))
  have := projection_dominant_of_dim dim f
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  have hu := affine k i
  have hv : IsAffineOpen V := hu.preimage f
  have : Nonempty U := patch_nonempty k i
  have : Nonempty V := by
    refine ⟨⟨genericPoint Y, ?_⟩⟩
    change f (genericPoint Y) ∈ U
    rw [isDominant_iff_genericPoint_eq.mp ‹IsDominant f›]
    exact Scheme.genericPoint_mem U
  have : IsNoetherianRing Γ(plane k, U) := IsLocallyNoetherian.component_noetherian ⟨U, hu⟩
  have : IsNoetherianRing Γ(Y, V) := IsLocallyNoetherian.component_noetherian ⟨V, hv⟩
  have : IsIntegrallyClosed Γ(plane k, U) := patch_normal k i
  have := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hv
  let A := Γ(plane k, U)
  let B := Γ(Y, V)
  let := (f.app U).hom.toAlgebra
  have : Module.Finite A B := f.finite_app U hu
  have : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (f.app_injective U)
  let := Coextension.action A B A
  let l : ModuleCat.of A A ≅ (sectionsFunctor U).obj (omega k) := (frame k i).toModuleIso
  let e := (Coextension.moduleCatEquiv A B A).trans
    ((ModuleCat.coextendScalars (f.app U).hom).mapIso l).toLinearEquiv
  have := source_reflexive A B
  exact ⟨Module.IsReflexive.of_split e.symm.toLinearMap e.toLinearMap
    (LinearMap.ext fun x ↦ e.apply_symm_apply x), e.finrank_eq.symm.trans (dual_rank_one A B)⟩

/-- On the three inverse images of the standard opens the same dualizing
sheaf is represented by nonzero ideals of the affine coordinate rings. -/
theorem ideal_atlas (amp : HasAmpleLine Y) (dim : topologicalKrullDim Y = 2) :
    ∃ M : Y.Modules, M.IsFinitePresentation ∧ DualizingAt k Y 2 M ∧
      ∃ U : Index.{u} → Y.Opens, iSup U = ⊤ ∧ ∀ i,
        ∃ (h : IsAffineOpen (U i)) (I : Ideal Γ(Y, U i)), I ≠ ⊥ ∧
          Nonempty (M.restrict h.fromSpec ≅ tilde (ModuleCat.of Γ(Y, U i) I)) := by
  obtain ⟨f, _, _⟩ := finite_plane_map (k := k) amp dim
  have := Scheme.IsSeparated.of_isSeparated (Y ↘ Spec (.of k))
  let D := atlas k
  let M := dual f (omega k) D
  refine ⟨M, dual_fp _ _ _, dualizing f D (plane_dualizing k),
    fun i ↦ f ⁻¹ᵁ patch k i, f.iSup_preimage_eq_top (covers k), ?_⟩
  intro i
  let U := patch k i
  let V := f ⁻¹ᵁ U
  have := projection_dominant_of_dim dim f
  have : Nonempty U := patch_nonempty k i
  have : Nonempty V := by
    refine ⟨⟨genericPoint Y, ?_⟩⟩
    change f (genericPoint Y) ∈ U
    rw [isDominant_iff_genericPoint_eq.mp ‹IsDominant f›]
    exact Scheme.genericPoint_mem U
  obtain ⟨ref, rank⟩ := dual_chart dim f i
  obtain ⟨I, ne, ⟨e⟩⟩ := rank_one_ideal rank
  refine ⟨(affine k i).preimage f, I, ne, ⟨chartEquiv (omega k) f D i ≪≫ ?_⟩⟩
  exact (tilde.functor Γ(Y, V)).mapIso e.toModuleIso

end Surfaces.Eff.CanonicalExistence
