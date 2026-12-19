/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveExtension
public import Surfaces.Eff.FiniteWitness

/-! # An integral height-one change detecting a nonsmooth regular curve

If the full change is nonreduced, use a finite witness, and pass through
simple subextensions only as long as the intermediate curve remains normal.
Exact constants ensure that the next simple extension is integral.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules Module
open scoped IntermediateField

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k] {p : ℕ}

theorem curve_change (const : Function.Bijective (baseRingToGlobalSections k X))
    (L : Type u) [Field L] [Algebra k L] [IsIntegral (Extend k L X)] :
    let _ := Extend.over k L X
    ∃ _ : (Extend k L X).IsCurveOver L,
      Scheme.genus L (Extend k L X) = Scheme.genus k X ∧
      Function.Bijective (baseRingToGlobalSections L (Extend k L X)) := by
  intro _
  let W := Extend k L X
  have sq : IsPullback (Extend.fst k L X) (W ↘ Spec (.of L)) (X ↘ Spec (.of k))
      (Spec.algebraMap k L) := Extend.square k L X
  have : IsProper (W ↘ Spec (.of L)) := MorphismProperty.of_isPullback sq inferInstance
  have : W.IsCurveOver L := ⟨(topologicalKrullDim_pullback_Spec_map_of_field (L := L) _).trans
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k)⟩
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  have := iso_of_exact const
  exact ⟨inferInstance, (Scheme.genus_def L W).trans
    ((finrank_cohomology_trivial_eq_of_isPullback sq 1).trans (Scheme.genus_def k X).symm),
    exact_of_iso (isIso_app_pullback_snd_of_flat _ _ (fun _ ↦
      Scheme.Hom.isIso_app_of_isIso_appTop _ _) ⊤)⟩

variable [IsNormalScheme X]

theorem smooth_of_normal_curve (const : Function.Bijective (baseRingToGlobalSections k X))
    (geom : GeomNormal k X) : Smooth (X ↘ Spec (.of k)) := by
  let L := AlgebraicClosure k
  have := extend_irreducible L const
  have := pullback_of_geometrically geom L (Spec.algebraMap k L)
  have : IsIntegral (Extend k L X) := isIntegral_of_irreducibleSpace_of_isReduced _
  let _ := Extend.over k L X
  obtain ⟨curve, _, _⟩ := curve_change const L
  let W := Extend k L X
  let ν := (W.fromSpecStalk (genericPoint W)).fromNormalization
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (W ↘ Spec (.of L))
  have := Scheme.IsCurveOver.isNoetherian L W
  have := Scheme.IsCurveOver.isRegular_normalization (X := W) L
  have := IsModification.isIso_of_isFinite ν
  have := TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion (inv ν)
  have sm : Smooth (Extend.base k L X) := Scheme.Hom.smooth_of_isRegularLocalRing_stalk _
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (Extend.square k L X).flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ sm

theorem normal_finite_tower (const : Function.Bijective (baseRingToGlobalSections k X))
    (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K]
    (good : ∀ (E : Type u) [Field E] [Algebra k E] [FiniteDimensional k E],
      (E →ₐ[k] K) → IsIntegral (Extend k E X) → IsNormalScheme (Extend k E X))
    (n : ℕ) (size : finrank k K ≤ n) : IsNormalScheme (Extend k K X) := by
  induction n generalizing k X with
  | zero => exact (not_lt.mpr size finrank_pos).elim
  | succ n ih =>
    by_cases z : (⊤ : IntermediateField k K) = ⊥
    · let b := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (0 : K))
        (top_unique (z.le.trans bot_le))
      exact good K (AlgHom.id _ _) (extend_integral_simple const b)
    obtain ⟨x, -, h⟩ := Set.not_subset.mp
      (show ¬ Set.univ ⊆ ((⊥ : IntermediateField k K) : Set K) from
        fun sub ↦ z (le_bot_iff.mp (fun y _ ↦ sub (Set.mem_univ y))))
    let B := k⟮x⟯
    have dim : finrank B K ≤ n := by
      have ne : finrank k B ≠ 1 :=
        mt IntermediateField.finrank_adjoin_simple_eq_one_iff.mp h
      have lt : finrank B K < finrank k K := by
        rw [← finrank_mul_finrank k B K]
        exact lt_mul_of_one_lt_left finrank_pos (by
          have := finrank_pos (R := k) (M := B)
          omega)
      omega
    let b : PowerBasis k B := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral x)
    have := extend_integral_simple const b
    let _ := Extend.over k B X
    obtain ⟨curve, _, cb⟩ := curve_change const B
    have := good B B.val inferInstance
    have goodB : ∀ (E : Type u) [Field E] [Algebra B E] [FiniteDimensional B E],
        (E →ₐ[B] K) → IsIntegral (Extend B E (Extend k B X)) →
        IsNormalScheme (Extend B E (Extend k B X)) := by
      intro E _ _ _ e int
      let _ := ((algebraMap B E).comp (algebraMap k B)).toAlgebra
      have : IsScalarTower k B E := .of_algebraMap_eq fun _ ↦ rfl
      have := Module.Finite.trans B (M := E) (R := k)
      let z := Extend.trans (F := k) (K := B) (C := X) E
      have := good E (e.restrictScalars k) (FieldLimit.integral_descend z.hom)
      exact IsNormalScheme.of_isOpenImmersion z.hom
    have := ih cb goodB dim
    exact IsNormalScheme.of_isOpenImmersion (Extend.trans (F := k) (K := B) (C := X) K).inv


theorem curve_witness [Fact p.Prime] [CharP k p] (test : RootNormality k p)
    (const : Function.Bijective (baseRingToGlobalSections k X))
    (bad : ¬ Smooth (X ↘ Spec (.of k))) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K),
      Frobenius.HeightOne p (algebraMap k K) ∧ IsIntegral (Extend k K X) ∧
      ¬ IsNormalScheme (Extend k K X) := by
  have hp := (Fact.out : p.Prime).one_lt
  by_cases red : GeometricallyReduced (X ↘ Spec (.of k))
  · let _ := (frobenius k p).toAlgebra
    have := extend_irreducible k const
    have := pullback_of_geometrically red.geometrically_isReduced k (Spec.algebraMap k k)
    exact ⟨k, inferInstance, inferInstance, fun z ↦ ⟨z, rfl⟩,
      isIntegral_of_irreducibleSpace_of_isReduced _, fun n ↦
        bad (smooth_of_normal_curve const (test hp _ n))⟩
  obtain ⟨K, field, alg, fin, height, fail⟩ := Canonical.finite_obstruction hp red
  by_contra! all
  have : IsNormalScheme (Extend k K X) := by
    refine normal_finite_tower const K ?_ _ le_rfl
    intro E _ _ _ e int
    refine all E _ _ ?_ int
    intro y
    obtain ⟨a, ha⟩ := height (e y)
    exact ⟨a, e.injective ((e.commutes a).trans (ha.trans (map_pow e y p).symm))⟩
  exact fail (extend_reduced_iff.mp inferInstance)

end Surfaces.Eff
