/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PolynomialChart
public import Surfaces.Eff.EulerDescent
public import Surfaces.Eff.GenusOne

/-! # Extension to the field of one parameter

The affine coordinate rings after rational base change are localizations
of polynomial rings. We retain the distinguished section and the chart
on every nonempty affine open for use in the twisted cover.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

/-- The hypotheses on the original variety, in arbitrary dimension. -/
structure RegularVariety (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    Prop where
  integral : IsIntegral X
  regular : TauCeti.AlgebraicGeometry.IsRegular X
  proper : IsProper (X ↘ Spec (.of k))
  ample : ∃ L : LineBundleClass X, L.IsAmple
  constants : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X)

variable {k : Type u} [Field k] {X S : Scheme.{u}} [X.Over (Spec (.of k))]

theorem regular_variety (h : RegularSurface k X) : RegularVariety k X :=
  ⟨h.integral, h.regularScheme, h.proper, h.ample, h.constants⟩

theorem RegularVariety.irreducible (h : RegularVariety k X) :
    GeometricallyIrreducible (X ↘ Spec (.of k)) := by
  have := h.integral
  have := h.regular
  have : GeometricallyIrreducible (X.fromSpecStalk (genericPoint X) ≫ (X ↘ Spec (.of k))) := by
    rw [Scheme.fromSpecStalk_genericPoint_comp_over]
    exact field_irreducible (exact_constants h.constants)
  exact GeometricallyIrreducible.of_comp_isDominant (X.fromSpecStalk (genericPoint X)) _

namespace Twist

open Opposite

variable [S.Over (Spec (.of (RatFunc k)))] {g : S ⟶ X}
  (q : IsPullback g (S ↘ Spec (.of (RatFunc k))) (X ↘ Spec (.of k))
    (Spec.algebraMap k (RatFunc k)))

noncomputable abbrev scalar (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    (U : Y.Opens) : k →+* Γ(Y, U) :=
  ((Y.baseRingToStructurePresheaf k).app (op U)).hom

theorem scalar_image {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] (a : k) :
    Y.germToFunctionField U (scalar k U a) = algebraMap k Y.functionField a := by
  have e := Scheme.baseRingToFunctionField_eq_comp_appLE k Y U
  rw [← Scheme.baseRingToStructurePresheaf_app_eq_appLE] at e
  exact (DFunLike.congr_fun e a).symm

include q

theorem chart [IsIntegral X] {U : X.Opens} [Nonempty U] (hu : IsAffineOpen U) :
    let _ := (g.app U).hom.toAlgebra
    Chart Γ(X, U) (scalar (RatFunc k) (g ⁻¹ᵁ U) RatFunc.X) := by
  intro _
  let _ := (scalar k U).toAlgebra
  let _ := (scalar (RatFunc k) (g ⁻¹ᵁ U)).toAlgebra
  let _ := ((g.app U).hom.comp (scalar k U)).toAlgebra
  have : IsScalarTower k Γ(X, U) Γ(S, g ⁻¹ᵁ U) := .of_algebraMap_eq' rfl
  have : IsScalarTower k (RatFunc k) Γ(S, g ⁻¹ᵁ U) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g U q.toCommSq
  have : Algebra.IsPushout k (RatFunc k) Γ(X, U) Γ(S, g ⁻¹ᵁ U) :=
    Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen q hu
  exact parameter Γ(X, U) k

theorem variety (h : RegularVariety k X) : RegularVariety (RatFunc k) S := by
  have := h.integral
  have := h.regular
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : IsAffineHom g := MorphismProperty.of_isPullback q.flip inferInstance
  have : IsProper (S ↘ Spec (.of (RatFunc k))) := MorphismProperty.of_isPullback q inferInstance
  have : TauCeti.AlgebraicGeometry.IsRegular S := by
    apply isRegular_iff_forall_exists_affineOpens.mpr
    intro s
    obtain ⟨U, hu, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := g s) (U := ⊤) trivial
    have : Nonempty U := ⟨⟨_, hx⟩⟩
    have : IsRegularRing Γ(X, U) := IsRegular.component_regular ⟨U, hu⟩
    let _ := (g.app U).hom.toAlgebra
    exact ⟨⟨_, hu.preimage g⟩, hx, (chart q hu).regular⟩
  have : IrreducibleSpace S := h.irreducible.geometrically_irreducibleSpace _ _ _ q
  have := isIntegral_of_irreducibleSpace_of_isReduced S
  obtain ⟨A, amp⟩ := h.ample
  refine ⟨inferInstance, inferInstance, inferInstance, ⟨_, LinearSystem.ample_inverse g amp⟩, ?_⟩
  let _ : Nonempty (⊤ : S.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
  exact ⟨(Scheme.Modules.baseRingToGlobalSections (RatFunc k) S).injective,
    exact_of_h0_one ((finrank_cohomology_trivial_eq_of_isPullback q 0).trans
      (finrank_cohomology_zero_trivial_eq_one_of_surjective k h.constants.2))⟩

theorem surface (h : RegularSurface k X) : RegularSurface (RatFunc k) S := by
  have := h.proper
  have a := variety q (regular_variety h)
  exact ⟨a.integral, (dimension_eq q).trans h.dimension, a.regular.isRegularLocalRing_stalk,
    a.proper, a.ample, a.constants⟩

end Twist

end Surfaces.Eff
