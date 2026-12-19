/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SystemSpace
public import Surfaces.Eff.VerticalFunctions
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PointSeparation

/-! # Pole divisors of degree at most one

A nonconstant function on a regular projective curve of positive
genus has at least two poles counted with degrees and multiplicities.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules

variable {k : Type u} [Field k] {B : Scheme.{u}} [B.Over (Spec (.of k))]

theorem constant_of_regular [IsIntegral B] [IsNoetherian B] [IsNormalScheme B]
    (const : Function.Bijective (baseRingToGlobalSections k B)) {w : B.functionField}
    (reg : ∀ j : CodimensionOnePoint B, 0 ≤ B.ord w (j : B)) :
    ∃ a : k, algebraMap k B.functionField a = w := by
  have : Nonempty (⊤ : B.Opens) := ⟨genericPoint B, trivial⟩
  obtain ⟨s, hs⟩ := Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isIntegrallyClosed
    (U := ⊤) (fun _ _ ↦ inferInstance) (fun j _ ↦ reg j)
  obtain ⟨a, rfl⟩ := const.2 s
  exact ⟨a, (Scheme.baseRingToFunctionField_apply k B a).trans hs⟩

variable [B.IsCurveOver k] {W : SchemeWeilDivisor B}

theorem point_le {X : Scheme.{u}} {D : SchemeWeilDivisor X} {i : CodimensionOnePoint X}
    (eff : 0 ≤ D) (pos : 0 < D i) : primeDiv i ≤ D := by
  intro j
  by_cases e : j = i
  · subst j
    rw [primeDiv, Finsupp.single_eq_same]
    exact pos
  rw [primeDiv, Finsupp.single_eq_of_ne e]
  exact eff j

theorem base_degree_pos (k : Type u) [Field k] {B : Scheme.{u}} [B.Over (Spec (.of k))]
    [B.IsCurveOver k] {W : SchemeWeilDivisor B} (eff : 0 ≤ W) (ne : W ≠ 0) :
    0 < baseDegree k W := by
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr ne
  have pos : 0 < W j := (eff j).lt_of_ne (Finsupp.mem_support_iff.mp hj).symm
  have le : primeDiv j ≤ W := point_le eff pos
  have h := SchemeWeilDivisor.relativeDegree_nonneg (B ↘ Spec (.of k)) (sub_nonneg.mpr le)
  rw [map_sub, sub_nonneg] at h
  exact (base_point_pos k j).trans_le h

theorem small_degree_point (eff : 0 ≤ W) (ne : W ≠ 0) (low : baseDegree k W ≤ 1) :
    ∃ j : CodimensionOnePoint B, W = primeDiv j ∧ (B ↘ Spec (.of k)).residueDegree j = 1 := by
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr ne
  have pos : 0 < W j := (eff j).lt_of_ne (Finsupp.mem_support_iff.mp hj).symm
  have le : primeDiv j ≤ W := point_le eff pos
  have high := base_point_pos k j
  have eq : W = primeDiv j := by
    by_contra bad
    have e := base_degree_pos k (sub_nonneg.mpr le) (sub_ne_zero.mpr bad)
    rw [map_sub] at e
    omega
  rw [eq, base_point_degree] at low
  rw [base_point_degree] at high
  exact ⟨j, eq, by omega⟩

theorem small_degree_constant [IsNormalScheme B] [IsNoetherian B]
    (const : Function.Bijective (baseRingToGlobalSections k B)) (gen : 0 < Scheme.genus k B)
    (eff : 0 ≤ W) (low : baseDegree k W ≤ 1) {w : B.functionField} (sec : InSystem W w) :
    ∃ a : k, algebraMap k B.functionField a = w := by
  by_cases hz : w = 0
  · exact ⟨0, by rw [hz, map_zero]⟩
  by_cases ne : W = 0
  · exact constant_of_regular const fun j ↦ by simpa [ne] using sec hz j
  obtain ⟨j, rfl, rat⟩ := small_degree_point eff ne low
  have : Fact (∀ y : B, Order.coheight y ≤ 1) := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩
  let _ : ∀ t : CodimensionOnePoint B, IsDiscreteValuationRing (B.presheaf.stalk (t : B)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨e⟩ := systemSpace_equiv k (primeDiv j)
  have rank : Module.finrank k (systemSpace k (primeDiv j)) = 1 := by
    rw [← e.finrank_eq, primeDiv_eq_ofPoint]
    exact SchemeWeilDivisor.finrank_cohomology_zero_sheaf_ofPoint_eq_one_of_genus_pos k rat gen
  let x : systemSpace k (primeDiv j) := ⟨1, (mem_systemSpace k _).mpr
    (fun _ i ↦ by simpa [Scheme.ord_one] using (show 0 ≤ primeDiv j i from eff i))⟩
  have nz : x ≠ 0 := fun eq ↦ one_ne_zero (congrArg Subtype.val eq)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' x nz).mp rank
    ⟨w, (mem_systemSpace k _).mpr sec⟩
  exact ⟨c, by simpa [x, Algebra.smul_def] using congrArg Subtype.val hc⟩

end Surfaces.Eff
