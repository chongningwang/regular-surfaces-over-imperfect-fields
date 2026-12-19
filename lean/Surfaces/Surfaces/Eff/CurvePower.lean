/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveHeight
public import Surfaces.Eff.CurveWitness

/-! # The exponent for a nonsmooth regular genus-one curve

The exponent uses genus drop and height descent. It is independent of
the characteristic restriction proved in CurveCorrection.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsCurveOver k] [IsNormalScheme X] {p : ℕ} [Fact p.Prime] [CharP k p]

/-- A concrete height-one extension witnessing the failure of normality suffices. -/
theorem curve_power_of_change
    (const : Function.Bijective (baseRingToGlobalSections k X))
    (gen : Scheme.genus k X = 1) {K : Type u} [Field K] [Algebra k K]
    (ht : Frobenius.HeightOne p (algebraMap k K)) [IsIntegral (Extend k K X)]
    (fail : ¬ IsNormalScheme (Extend k K X))
    {M : LineBundleClass X} (deg : eulerDegree k M = 0) : M ^ p = 1 := by
  have := ht.integral (Fact.out : p.Prime).pos
  let W := Extend k K X
  let _ := Extend.over k K X
  let f := Extend.fst k K X
  have sq : IsPullback f (W ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.algebraMap k K) := Extend.square k K X
  have : IsIntegralHom (Spec.algebraMap k K) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have : IsIntegralHom f := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Surjective f := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨curve, one, -⟩ := curve_change const K
  let N := (W.fromSpecStalk (genericPoint W)).normalization
  let ν : N ⟶ W := (W.fromSpecStalk (genericPoint W)).fromNormalization
  let _ : N.Over (Spec (.of K)) := ⟨ν ≫ W ↘ Spec (.of K)⟩
  have : ν.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (W ↘ Spec (.of K))
  have := Scheme.IsCurveOver.isNoetherian K W
  have : N.IsCurveOver K := Scheme.IsCurveOver.of_isModification K ν
  have vanish : Scheme.genus K N = 0 := singular_genus_one (one.trans gen) fail
  have height := height_generic f (extend_height ht)
  apply height_descent (ν ≫ f)
  · intro z
    obtain ⟨u, rfl⟩ := (Modification.bijective ν).2 z
    obtain ⟨a, ha⟩ := height u
    exact ⟨a, by
      rw [Scheme.Hom.functionFieldMap_comp, CommRingCat.hom_comp, RingHom.comp_apply, ha,
        map_pow]⟩
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  apply trivial_of_genus_zero vanish
  rw [← pullback_comp, curve_degree_formula ν (k := K) rfl, eulerDegree_pullback sq, deg, mul_zero]

theorem curve_power (test : RootNormality k p)
    (const : Function.Bijective (baseRingToGlobalSections k X))
    (gen : Scheme.genus k X = 1) (bad : ¬ Smooth (X ↘ Spec (.of k)))
    {M : LineBundleClass X} (deg : eulerDegree k M = 0) : M ^ p = 1 := by
  obtain ⟨K, field, alg, ht, int, fail⟩ := curve_witness test const bad
  exact curve_power_of_change const gen ht fail deg

end Surfaces.Eff
