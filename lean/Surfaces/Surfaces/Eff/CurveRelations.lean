/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PowerRelations
public import Surfaces.Eff.CurvePower
public import Surfaces.Eff.CoordinateExtension

/-! # Detecting a nonsmooth point by a regular sum of p-th powers

Integral closure fails at some stalk of a height-one change. Expand
the offending rational function in constants and take its p-th power.
Normality downstairs gives the desired relation.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Surfaces.Red.Canonical CategoryTheory.Limits Scheme.Modules

variable {k K : Type u} [Field k] [Field K] {X Y : Scheme.{u}} {p : ℕ}

/-- The local ring at a point, viewed inside the function field. -/
noncomputable abbrev ringAt [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

theorem constant_mem [IsIntegral X] [X.Over (Spec (.of k))] (x : X) (a : k) :
    algebraMap k X.functionField a ∈ ringAt x :=
  ⟨_, (IsScalarTower.algebraMap_apply k (X.presheaf.stalk x) X.functionField a).symm⟩

theorem integral_power [IsIntegral X] [IsIntegral Y] [IsNormalScheme X]
    (f : Y ⟶ X) [IsDominant f] (x : Y) (hp : 0 < p)
    (ht : Frobenius.HeightOne p (f.stalkMap x).hom)
    {y : Y.functionField} (hy : _root_.IsIntegral (Y.presheaf.stalk x) y)
    {z : X.functionField} (e : f.functionFieldMap.hom z = y ^ p) :
    z ∈ ringAt (f x) := by
  let A := X.presheaf.stalk (f x)
  let B := Y.presheaf.stalk x
  let _ := (f.stalkMap x).hom.toAlgebra
  let _ := f.functionFieldMap.hom.toAlgebra
  have : Algebra.IsIntegral A B := Frobenius.HeightOne.integral hp ht
  let _ := ((algebraMap B Y.functionField).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B Y.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A X.functionField Y.functionField :=
    .of_algebraMap_eq fun a ↦ (f.functionFieldMap_algebraMap_stalk x a).symm
  let j := IsScalarTower.toAlgHom A X.functionField Y.functionField
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  apply (isIntegral_algHom_iff j j.injective).mp
  change _root_.IsIntegral A (f.functionFieldMap.hom z)
  rw [e]
  exact (isIntegral_trans y hy : _root_.IsIntegral A y).pow p

variable [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsNormalScheme X]

/-- Some combination is regular even though at least one summand has a pole. -/
structure PoleRelation (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] (p : ℕ) (b : X) where
  ι : Type u
  fintype : Fintype ι
  a : ι → k
  z : ι → X.functionField
  independent : let _ := fintype; PowerIndependent p a
  regular : let _ := fintype; powerSum p z a ∈ ringAt b
  pole : ∃ i, z i ∉ ringAt b

theorem pole_relation [Fact p.Prime] [CharP k p] (test : RootNormality k p)
    (const : Function.Bijective (baseRingToGlobalSections k X))
    (bad : ¬ Smooth (X ↘ Spec (.of k))) : ∃ b : X, Nonempty (PoleRelation k p b) := by
  obtain ⟨K, field, alg, ht, int, fail⟩ := curve_witness test const bad
  have hp := (Fact.out : p.Prime).pos
  have := ht.integral hp
  let W := Extend k K X
  let _ := Extend.over k K X
  let π : W ⟶ pullback (X ↘ Spec (.of k)) (Spec.algebraMap k K) := 𝟙 _
  let f := π ≫ Extend.fst k K X
  have ov : π ≫ Extend.base k K X = W ↘ Spec (.of K) := Category.id_comp _
  have : Surjective (Extend.fst k K X) :=
    MorphismProperty.of_isPullback (Extend.square k K X).flip inferInstance
  have : IsDominant f := inferInstance
  have heights : ∀ y, Frobenius.HeightOne p (f.stalkMap y).hom := by
    rw [show f = Extend.fst k K X from Category.id_comp _]
    exact extend_height ht
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := ((algebraMap K W.functionField).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K W.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have tower := base_tower π ov (inferInstanceAs (IsDominant f))
  have gen : IntermediateField.adjoin X.functionField (Set.range (algebraMap K W.functionField))
      = ⊤ := compositum π ov (by unfold π; rw [Category.comp_id]; infer_instance)
  have ht' : Frobenius.HeightOne p (algebraMap X.functionField W.functionField) :=
    height_generic f heights
  have := ht'.integral hp
  have := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have := expChar_of_injective_algebraMap (algebraMap K W.functionField).injective p
  by_contra! good
  refine fail ⟨fun _ ↦ inferInstance, fun x ↦ (isIntegrallyClosed_iff W.functionField).mpr ?_⟩
  intro y hy
  obtain ⟨ι, fin, u, z, lin, eq⟩ := compositum_sum (k := k) gen y
  choose a e using fun i ↦ ht (u i)
  have pow := compositum_pow e z (L := W.functionField)
  rw [eq] at pow
  have reg := integral_power f x hp (heights x) hy pow.symm
  have ok (i) : z i ∈ ringAt (f x) := by
    by_contra no
    exact (good (f x)).false ⟨ι, fin, a, z, power_independent u lin e, reg, i, no⟩
  change y ∈ ringAt x
  rw [← eq]
  apply Subring.sum_mem
  intro i _
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ ((preimage_stalk f rfl hp heights x (z i)).mpr (ok i))
    (constant_mem x (u i))


namespace PoleRelation

variable {b : X} (r : PoleRelation k p b)

instance : Fintype r.ι := r.fintype

include r

omit [IsNormalScheme X] in
theorem closed : IsClosed {b} := by
  apply Scheme.isClosed_singleton_of_ne_genericPoint
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  rintro rfl
  obtain ⟨i, hi⟩ := r.pole
  exact hi ⟨r.z i, by
    simp only [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl,
      CommRingCat.hom_id, RingHom.id_apply]⟩

theorem detects (hp : 0 < p) : ∃ x : k, (∀ t, x ≠ t ^ p) ∧
    ∀ d : Derivation ℤ k k, d x ≠ 0 → ∃ v : r.ι → k, powerSum p r.z v ∈ ringAt b ∧
      powerSum p r.z (fun i ↦ d (v i)) ∉ ringAt b := by
  classical
  let R : Submodule k X.functionField :=
    { (ringAt b).toAddSubgroup with
      smul_mem' := fun c _ h ↦ by
        rw [Algebra.smul_def]
        exact (ringAt b).mul_mem (constant_mem b c) h }
  let V := R.comap (powerSum p r.z)
  have lt : V < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h ↦ ?_
    obtain ⟨i, hi⟩ := r.pole
    have mem : (Pi.single i 1 : r.ι → k) ∈ V := by rw [h]; trivial
    change (∑ j, (Pi.single i 1 : r.ι → k) j • r.z j ^ p) ∈ ringAt b at mem
    rw [Finset.sum_eq_single i] at mem
    · rw [Pi.single_eq_same, one_smul] at mem
      obtain ⟨a, ha⟩ := mem
      apply hi
      exact IsIntegrallyClosed.algebraMap_eq_of_integral
        (_root_.IsIntegral.of_pow hp (by rw [← ha]; exact isIntegral_algebraMap))
    · exact fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zero_smul]
    simp
  exact differential_span (V := V) lt hp r.independent r.regular

end PoleRelation

end Surfaces.Eff
