/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Constants
public import Surfaces.Red.Intersection.GeometricCurve
public import Surfaces.Red.Models.Projective.ProjectiveImage
public import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
public import TauCeti.RingTheory.LocalRing.ResidueField.Fiber
public import TauCeti.RingTheory.RegularLocalRing.Flat
public import TauCeti.RingTheory.TensorProduct.Reduced

/-! # Regular surfaces after separable algebraic extension -/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]

/-- The fibers of scalar extension are reduced and zero-dimensional, even for
an infinite separable algebraic extension. -/
theorem regular_tensor [Algebra.IsSeparable k K] (A : Type u) [CommRing A] [Algebra k A]
    [IsRegularRing A] [IsNoetherianRing (A ⊗[k] K)] : IsRegularRing (A ⊗[k] K) := by
  apply TauCeti.IsRegularRing.of_flat_of_isRegularRing_fiber (R := A)
  intro P prime
  let F := P.ResidueField
  let e := Algebra.TensorProduct.cancelBaseChange k A A F K
  have : IsNoetherianRing (F ⊗[k] K) :=
    isNoetherianRing_of_ringEquiv (P.Fiber (A ⊗[k] K)) e.toRingEquiv
  have : Ring.KrullDimLE 0 (F ⊗[k] K) :=
    Ring.krullDimLE_zero_iff.mpr fun q _ ↦
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := F) q inferInstance
  have : IsRegularRing (F ⊗[k] K) := by
    refine isRegularRing_iff.mpr fun q _ ↦ ?_
    have : Ring.KrullDimLE 0 (Localization.AtPrime q) :=
      .of_isLocalization q q.mem_minimalPrimes_of_krullDimLE_zero _
    let _ : Field (Localization.AtPrime q) := Ring.KrullDimLE.isField_of_isReduced.toField
    infer_instance
  exact IsRegularRing.of_ringEquiv e.symm.toRingEquiv

/-- The projection along an algebraic field extension is integral. -/
theorem scalarProjection_integral [Algebra.IsIntegral k K] (X : Scheme.{u})
    [X.Over (Spec (.of k))] : IsIntegralHom (scalarProjection k X K) := by
  have : IsIntegralHom (Spec.algebraMap k K) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  exact inferInstanceAs (IsIntegralHom (pullback.fst _ _))

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] (h : RegularSurface k X)

include h

/-- Flat base change of global sections preserves the exact constant field. -/
theorem RegularSurface.scalar_constants :
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections K (scalarExtension k X K)) := by
  have := h.proper
  have : CompactSpace X := compactSpace_of_universallyClosed (X ↘ Spec (.of k))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  have sq := isPushout_baseRingToStructurePresheaf_app_of_flat
    (R := k) (R' := K) (g := scalarProjection k X K) (IsPullback.of_hasPullback _ _)
    (W := ⊤) isCompact_univ isQuasiSeparated_univ (W' := ⊤) rfl
  rw [Scheme.baseRingToStructurePresheaf_app_top, Scheme.baseRingToStructurePresheaf_app_top] at sq
  have := sq.isIso_inr_of_isIso ((ConcreteCategory.isIso_iff_bijective _).mpr h.constants)
  exact ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom
    (Scheme.Modules.baseRingToGlobalSections K (scalarExtension k X K)))

/-- Stalk regularity follows from the regular rings on the pulled-back affine charts. -/
theorem RegularSurface.scalar_regular [Algebra.IsSeparable k K] (x : scalarExtension k X K) :
    IsRegularLocalRing ((scalarExtension k X K).presheaf.stalk x) := by
  let Y := scalarExtension k X K
  let g := scalarProjection k X K
  have := h.proper
  have := h.regularScheme
  have : IsProper (Y ↘ Spec (.of K)) := inferInstanceAs (IsProper (pullback.snd _ _))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  obtain ⟨U, aff, hx, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (g x))
  let V := g ⁻¹ᵁ U
  have : IsIntegralHom g := scalarProjection_integral K X (k := k)
  have av : IsAffineOpen V := aff.preimage g
  have := IsLocallyNoetherian.component_noetherian ⟨U, aff⟩
  have := IsLocallyNoetherian.component_noetherian ⟨V, av⟩
  have : IsRegularRing Γ(X, U) :=
    (isRegularRing_iff_isRegularLocalRing_stalk aff).mpr fun y _ ↦ h.regular y
  have H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := IsPullback.of_hasPullback _ _
  let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (.op U)).hom.toAlgebra
  let _ : Algebra K Γ(Y, V) := ((Y.baseRingToStructurePresheaf K).app (.op V)).hom.toAlgebra
  let _ : Algebra Γ(X, U) Γ(Y, V) := (g.appLE U V le_rfl).hom.toAlgebra
  let _ : Algebra k Γ(Y, V) := ((algebraMap K Γ(Y, V)).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K Γ(Y, V) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k Γ(X, U) Γ(Y, V) := .of_algebraMap_eq fun r ↦
    congr($(baseRingToStructurePresheaf_app_comp_appLE_of_isPullback H le_rfl) r).symm
  have : Algebra.IsPushout k Γ(X, U) K Γ(Y, V) := CommRingCat.isPushout_iff_isPushout.mp
    (isPushout_baseRingToStructurePresheaf_app_of_flat H aff.isCompact aff.isQuasiSeparated rfl)
  let e := Algebra.IsPushout.equiv k Γ(X, U) K Γ(Y, V)
  have := isNoetherianRing_of_ringEquiv _ e.symm.toRingEquiv
  have := regular_tensor K Γ(X, U) (k := k)
  have := IsRegularRing.of_ringEquiv e.toRingEquiv
  exact isRegularLocalRing_stalk_of_isRegularRing av hx

/-- All six surface conditions pass to a separable algebraic extension. -/
theorem RegularSurface.separable_extension [Algebra.IsSeparable k K] :
    RegularSurface K (scalarExtension k X K) := by
  let Y := scalarExtension k X K
  have := h.proper
  have : IsProper (Y ↘ Spec (.of K)) := inferInstanceAs (IsProper (pullback.snd _ _))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  have : TauCeti.AlgebraicGeometry.IsRegular Y := ⟨h.scalar_regular K⟩
  have : IrreducibleSpace Y :=
    pullback_of_geometrically h.irreducible.geometrically_irreducibleSpace K (Spec.algebraMap k K)
  have := scalarProjection_integral K X (k := k)
  obtain ⟨A, ample⟩ := h.ample
  exact ⟨(isIntegral_iff_irreducibleSpace_and_isReduced Y).mpr ⟨inferInstance, inferInstance⟩,
    (topologicalKrullDim_pullback_Spec_map_of_field (L := K) (X ↘ Spec (.of k))).trans h.dimension,
    h.scalar_regular K, inferInstance,
    ⟨_, LinearSystem.ample_inverse (scalarProjection k X K) ample⟩, h.scalar_constants K⟩

end Surfaces.Red
