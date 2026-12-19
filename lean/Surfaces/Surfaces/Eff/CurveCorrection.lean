/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveDivisibility
public import Surfaces.Eff.NormalizeCover
public import Surfaces.Eff.FiniteNonnormal

/-! # The relative canonical divisor for a curve after extending constants

Use finite adjunction for the integral dual and the determinant of
a p-basis from the constants. The degree argument only needs divisibility
of the resulting divisor class.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Canonical Scheme.Modules MonoidalCategory

namespace GenusDrop

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k] [IsNormalScheme X] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem of_height [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsNormalScheme Y]
    (f : Y ⟶ X) [f.IsOver (Spec (.of k))] [IsDominant f] [IsFinite f]
    (can : DualizingAt k X 1 (𝟙_ X.Modules)) (zero : Scheme.genus k Y = 0)
    (height : ∀ t, Frobenius.HeightOne p (f.stalkMap t).hom)
    {S : Set Y.functionField} (nonempty : S.Nonempty)
    (gen : let _ := f.functionFieldMap.hom.toAlgebra;
      IntermediateField.adjoin X.functionField S = ⊤)
    (reg : ∀ z ∈ S, ∀ t : CodimensionOnePoint Y, z ∈ localRing t) : p = 2 ∨ p = 3 := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have := Scheme.IsCurveOver.isNoetherian k Y
  have (t : CodimensionOnePoint Y) : IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  have hp := (Fact.out : p.Prime).one_lt
  have := expChar_of_injective_algebraMap (algebraMap k X.functionField).injective p
  let _ := f.functionFieldMap.hom.toAlgebra
  obtain ⟨D, dual⟩ := exists_duality f hp height
  have homeo := height_homeomorph f (by omega : 0 < p) height
  obtain ⟨tr, bij⟩ := relative_adjunction f homeo (by omega : 0 < p) height rfl dual
  have d := DualizingAt.adjunction f homeo can tr bij
  obtain ⟨fin, ht⟩ := height_at f (by omega : 0 < p) (genericPoint Y) height
  have := inseparable ht
  obtain ⟨n, dim⟩ := IsPurelyInseparable.finrank_eq_pow X.functionField Y.functionField p
  have bases := local_bases f hp height dim
  have := expChar_of_injective_algebraMap (algebraMap X.functionField Y.functionField).injective p
  have rel := relative_of_duality hp ht bases (fun _ b ↦ top_ne hp ht dim b) dual
  obtain ⟨x, hx, e⟩ := generators hp ht dim.le nonempty gen
  have gx : Algebra.adjoin X.functionField (Set.range x) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z), e]
    rfl
  obtain ⟨C, u, -, eq, -⟩ := correction hp ht bases rel x gx
    (fun t i ↦ reg _ (hx (Set.mem_range_self i)) t) (top_ne hp ht dim gx)
  exact divisor hp zero d eq

end GenusDrop

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k] [IsNormalScheme X] {p : ℕ} [Fact p.Prime] [CharP k p]

/-- The characteristic restriction on a nonsmooth curve of genus one.
No geometric reducedness is assumed. -/
theorem genus_one_characteristic (test : RootNormality k p) (dual : CurveDuality k)
    (const : Function.Bijective (baseRingToGlobalSections k X))
    (gen : Scheme.genus k X = 1) (bad : ¬ Smooth (X ↘ Spec (.of k))) : p = 2 ∨ p = 3 := by
  obtain ⟨E, _, _, he, int, fail⟩ := curve_witness test const bad
  obtain ⟨K, _, _, fin, ht, _, nn⟩ :=
    finite_nonnormal_change (Fact.out : p.Prime).pos he int fail
  let W := Extend k K X
  let _ := Extend.over k K X
  let g := Extend.fst k K X
  have sq : IsPullback g (W ↘ Spec (.of K)) (X ↘ Spec (.of k)) (Spec.algebraMap k K) :=
    Extend.square k K X
  have : IsFinite (Spec.algebraMap k K) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr fin)
  have : IsFinite g := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Surjective g := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨curve, one, -⟩ := curve_change const K
  let j := W.fromSpecStalk (genericPoint W)
  let N := j.normalization
  let ν : N ⟶ W := j.fromNormalization
  let _ : N.Over (Spec (.of K)) := ⟨ν ≫ W ↘ Spec (.of K)⟩
  have : ν.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (W ↘ Spec (.of K))
  have := Scheme.IsCurveOver.isNoetherian K W
  have : N.IsCurveOver K := Scheme.IsCurveOver.of_isModification K ν
  have := isNormalScheme_normalization_of_field (K := W.functionField) j
  have vanish : Scheme.genus K N = 0 := singular_genus_one (one.trans gen) nn
  have height := height_generic g (extend_height ht)
  let f := ν ≫ g
  have ht' : Frobenius.HeightOne p f.functionFieldMap.hom := by
    intro z
    obtain ⟨u, rfl⟩ := (Modification.bijective ν).2 z
    obtain ⟨a, ha⟩ := height u
    exact ⟨a, by
      unfold f
      rw [Scheme.Hom.functionFieldMap_comp, CommRingCat.hom_comp, RingHom.comp_apply,
        ha, map_pow]⟩
  let _ : N.Over (Spec (.of k)) := ⟨f ≫ X ↘ Spec (.of k)⟩
  have : f.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsProper (N ↘ Spec (.of k)) := inferInstanceAs (IsProper (f ≫ X ↘ Spec (.of k)))
  have : N.IsCurveOver k := ⟨Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := N) K⟩
  have zero : Scheme.genus k N = 0 := by
    rw [Scheme.genus_def] at vanish ⊢
    have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one K
      (X := N) (Scheme.IsCurveOver.topologicalKrullDim_eq_one K).le 1
    have := Module.finrank_zero_iff.mp vanish
    exact Module.finrank_zero_of_subsingleton
  refine GenusDrop.of_height f (genus_one_dual dual const gen) zero (height_stalk f ht')
    (Set.range_nonempty (algebraMap K N.functionField)) ?_ ?_
  · have : IsIso ν.functionFieldMap :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (Modification.bijective ν)
    apply compositum ν rfl
    rw [← ν.SpecMap_functionFieldMap_fromSpecStalk]
    infer_instance
  rintro z ⟨a, rfl⟩ t
  exact constant_mem (t : N) a

end Surfaces.Eff
