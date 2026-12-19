/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BisectionLower

/-! # Riemann–Roch dimensions on a regular curve

We keep the dimension of the field of constants in the lower bound.
The high-degree equality is used only on the base with exact constants.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules Scheme.CartierDivisor

variable {k : Type u} [Field k] {B : Scheme.{u}} [B.Over (Spec (.of k))]
  [B.IsCurveOver k] [IsNormalScheme B] [IsNoetherian B]

theorem curve_cartier (k : Type u) [Field k] {B : Scheme.{u}} [B.Over (Spec (.of k))]
    [B.IsCurveOver k] [IsNormalScheme B] [IsNoetherian B] (W : SchemeWeilDivisor B) :
    ∃ Q : Scheme.CartierDivisor B, Q.toWeilDivisor = W ∧
      eulerDegree k Q.toLineBundleClass = baseDegree k W := by
  have := TauCeti.AlgebraicGeometry.IsRegular.of_isNormalScheme_of_topologicalKrullDim_le_one
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := B) k).le
  have dim := Scheme.IsCurveOver.coheight_le_one (k := k) (X := B)
  have (x : B) : UniqueFactorizationMonoid (B.presheaf.stalk x) :=
    IsRegular.uniqueFactorizationMonoid_stalk x ((dim x).trans (by norm_num))
  have (t : CodimensionOnePoint B) : IsDiscreteValuationRing (B.presheaf.stalk (t : B)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨Q, rfl⟩ := toWeilDivisorHom_surjective W
  rw [toWeilDivisorHom_apply]
  exact ⟨Q, rfl, by rw [eulerDegree_toLineBundleClass dim, relativeDegree_apply]⟩

theorem cartier_system {Q : Scheme.CartierDivisor B} (P : InvertibleSheaf B)
    (rep : mk P = Q.toLineBundleClass) :
    Module.finrank k (Cohomology P.obj 0) = Module.finrank k (systemSpace k Q.toWeilDivisor) := by
  let _ : ∀ t : CodimensionOnePoint B, IsDiscreteValuationRing (B.presheaf.stalk (t : B)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨iso⟩ := toLineBundleClass_eq_mk_iff.mp rep.symm
  obtain ⟨b⟩ := systemSpace_equiv k Q.toWeilDivisor
  exact ((cohomologyBaseLinearEquivOfIso k
    (iso.symm ≪≫ Canonical.Normal.sheafIsoToWeilDivisor Q) 0).trans b).finrank_eq

@[expose]
noncomputable def curveEuler (k : Type u) [Field k] (B : Scheme.{u}) [B.Over (Spec (.of k))]
    [B.IsCurveOver k] :
    ℤ :=
  (Module.finrank k (Cohomology (InvertibleSheaf.trivial B).obj 0) : ℤ) - Scheme.genus k B

theorem cartier_system_lower (Q : Scheme.CartierDivisor B) :
    eulerDegree k Q.toLineBundleClass + curveEuler k B ≤
      (Module.finrank k (systemSpace k Q.toWeilDivisor) : ℤ) := by
  obtain ⟨P, rep⟩ := mk_surjective Q.toLineBundleClass
  rw [← cartier_system P rep, ← rep, eulerDegree_mk,
    InvertibleSheaf.eulerDegree_eq_finrank_sub, curveEuler, Scheme.genus_def]
  omega

theorem curve_system_lower (W : SchemeWeilDivisor B) :
    baseDegree k W + curveEuler k B ≤ (Module.finrank k (systemSpace k W) : ℤ) := by
  obtain ⟨Q, rfl, rep⟩ := curve_cartier k W
  rw [← rep]
  exact cartier_system_lower Q

theorem curve_system_high (const : Function.Bijective (baseRingToGlobalSections k B))
    {W : SchemeWeilDivisor B} (high : 2 * (Scheme.genus k B : ℤ) - 2 < baseDegree k W) :
    (Module.finrank k (systemSpace k W) : ℤ) = baseDegree k W + 1 - Scheme.genus k B := by
  let _ : ∀ t : CodimensionOnePoint B, IsDiscreteValuationRing (B.presheaf.stalk (t : B)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨Q, rfl, rep⟩ := curve_cartier k W
  obtain ⟨P, eq⟩ := mk_surjective Q.toLineBundleClass
  rw [← cartier_system P eq]
  rw [← rep, ← eq, eulerDegree_mk, Scheme.genus_def] at high ⊢
  exact InvertibleSheaf.finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus
    (Scheme.IsCurveOver.coheight_le_one (k := k)) (Scheme.IsCurveOver.isFunctionField (k := k))
    (exact_constants const) P high

theorem high_divisor (k : Type u) [Field k] (B : Scheme.{u}) [B.Over (Spec (.of k))]
    [B.IsCurveOver k] (j : CodimensionOnePoint B) :
    ∃ W : SchemeWeilDivisor B, 2 * (Scheme.genus k B : ℤ) - 2 < baseDegree k W := by
  refine ⟨(2 * Scheme.genus k B) • primeDiv j, ?_⟩
  rw [map_nsmul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have := base_point_pos k j
  nlinarith [Int.natCast_nonneg (Scheme.genus k B)]

end Surfaces.Eff
