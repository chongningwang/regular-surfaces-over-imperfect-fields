/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BoundedBlowdowns
public import Surfaces.Eff.ProjectionDepth
public import Surfaces.Eff.ProjectionNormal

/-! # Canonical lines on regular projective surfaces over arbitrary fields -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red

namespace Surfaces.Eff.CanonicalExistence

universe u

variable (k : Type u) [Field k]

theorem projectionDuals : ProjectionDuals k := by
  intro Y _ h f _ _ i
  have := h.integral
  have := h.regularScheme
  have := h.proper
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  have := plane_proper k
  have := isNoetherian_of_finiteType (plane k ↘ Spec (.of k))
  have := projection_dominant h f
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  let U := patch k i
  let V := f ⁻¹ᵁ U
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
  have : IsRegularRing Γ(Y, V) :=
    (isRegularRing_iff_isRegularLocalRing_stalk hv).mpr fun x _ ↦ h.regular x
  have : IsIntegrallyClosed Γ(plane k, U) := patch_normal k i
  have := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hv
  let _ := (f.app U).hom.toAlgebra
  have : Module.Finite Γ(plane k, U) Γ(Y, V) := f.finite_app U hu
  have : FaithfulSMul Γ(plane k, U) Γ(Y, V) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (f.app_injective U)
  apply source_dualLine Γ(plane k, U) Γ(Y, V)
  refine le_trans ?_ h.dimension.le
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(Y, V)]
  change topologicalKrullDim (Spec Γ(Y, V)) ≤ _
  rw [← IsHomeomorph.topologicalKrullDim_eq _ hv.isoSpec.hom.homeomorph.isHomeomorph]
  exact topologicalKrullDim_subspace_le Y V

theorem canonicalExists : CanonicalExists k :=
  (canonical_iff_projectionDuals k).mpr (projectionDuals k)

theorem resolutionTheory_iff_resolution : ResolutionTheory k ↔ SurfaceResolution k :=
  ⟨fun h ↦ h.resolve, fun r ↦ (resolutionTheory_iff k).mpr ⟨r, canonicalExists k⟩⟩

theorem geometry_iff_resolution_bounded :
    SurfaceGeometry k ↔ SurfaceResolution k ∧ BoundedBlowdowns k := by
  rw [geometry_iff_projectionDuals]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, projectionDuals k, h.2⟩⟩

theorem geometry_iff_resolution : SurfaceGeometry k ↔ SurfaceResolution k := by
  rw [geometry_iff_resolution_bounded]
  exact ⟨And.left, fun h ↦ ⟨h, boundedBlowdowns k⟩⟩

end Surfaces.Eff.CanonicalExistence
