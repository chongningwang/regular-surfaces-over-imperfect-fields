/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.ExceptionalCurves.Blocks
public import Surfaces.Red.Constants
public import TauCeti.AlgebraicGeometry.Curves.Genus.Zero

/-! # The numerical criterion for exceptional curves of the first kind -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass Module

namespace Surfaces.Red.Curve

universe u

variable {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]

/-- A genus-zero integral curve carrying a line bundle of degree minus its
weight is regular. The degree bounds the constants of its normalization. -/
theorem regular_of_degree (L : LineBundleClass C) (hg : Scheme.genus k C = 0)
    (neg : eulerDegree k L < 0)
    (deg : eulerDegree k L = -(finrank k (Cohomology (InvertibleSheaf.trivial C).obj 0) : ℤ)) :
    IsRegular C := by
  let N := (C.fromSpecStalk (genericPoint C)).normalization
  let a : N ⟶ C := (C.fromSpecStalk (genericPoint C)).fromNormalization
  let _ : N.Over (Spec (.of k)) := ⟨a ≫ C ↘ Spec (.of k)⟩
  have : a.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsFinite a :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (C ↘ Spec (.of k))
  have := Scheme.IsCurveOver.isNoetherian k C
  have : N.IsCurveOver k := Scheme.IsCurveOver.of_isModification k a
  have dvd := LineBundleClass.finrank_cohomology_zero_trivial_dvd_eulerDegree k
    (isField_of_universallyClosed k (N ↘ Spec (.of k))) (pullback a L)
  rw [Modification.degree k a, deg, dvd_neg] at dvd
  have le := Int.le_of_dvd (by omega) dvd
  have eq := Scheme.genus_add_finrank_cohomology_zero_of_isModification k a
  apply (Scheme.IsCurveOver.isRegular_iff_finrank_globalSections_cokernel_fromNormalization_eq_zero
    k).mpr
  unfold a at eq
  omega

/-- The structure map to the spectrum of the constants of a proper integral curve. -/
theorem constant_base (k : Type u) [Field k] (C : Scheme.{u})
    [C.Over (Spec (.of k))] [C.IsCurveOver k] :
    ∃ (K : Type u) (_ : Field K) (_ : C.Over (Spec (.of K))),
      C.IsCurveOver K ∧ Function.Bijective (baseRingToGlobalSections K C) := by
  let K := ↥Γ(C, ⊤)
  let _ : Field K := (isField_of_universallyClosed k (C ↘ Spec (.of k))).toField
  let _ : C.Over (Spec (.of K)) := ⟨C.toSpecΓ⟩
  let f := (Scheme.ΓSpecIso (.of k)).inv ≫ (C ↘ Spec (.of k)).appTop
  have comp : C.toSpecΓ ≫ Spec.map f = C ↘ Spec (.of k) := by
    rw [show f = _ from rfl, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
      ← SpecMap_ΓSpecIso_hom, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
      Spec.map_id, Category.comp_id]
  have : IsProper (C.toSpecΓ ≫ Spec.map f) := by rw [comp]; infer_instance
  have : IsProper (C ↘ Spec (.of K)) := IsProper.of_comp C.toSpecΓ (Spec.map f)
  refine ⟨K, inferInstance, inferInstance, ?_, ?_⟩
  · constructor
    exact Scheme.IsCurveOver.topologicalKrullDim_eq_one k
  have id (x : K) : baseRingToGlobalSections K C x = x := by
    rw [baseRingToGlobalSections_apply]
    change ((Scheme.ΓSpecIso Γ(C, ⊤)).inv ≫ C.toSpecΓ.appTop).hom x = x
    rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
    rfl
  exact ⟨fun x y eq ↦ (id x).symm.trans (eq.trans (id y)), fun x ↦ ⟨x, id x⟩⟩

/-- The line bundle becomes a degree minus one bundle on the projective
line over the exact field of constants. -/
theorem line_of_degree (L : LineBundleClass C) (hg : Scheme.genus k C = 0)
    (neg : eulerDegree k L < 0)
    (deg : eulerDegree k L = -(finrank k (Cohomology (InvertibleSheaf.trivial C).obj 0) : ℤ)) :
    ∃ (K : Type u) (_ : Field K) (e : projectiveLine K ≅ C),
      eulerDegree K (pullback e.hom L) = -1 := by
  have := regular_of_degree L hg neg deg
  have := Scheme.IsCurveOver.isNoetherian k C
  have (t : CodimensionOnePoint C) : IsDiscreteValuationRing (C.presheaf.stalk (t : C)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨K, field, over, curve, const⟩ := constant_base k C
  have hdim := Scheme.IsCurveOver.coheight_le_one (k := K) (X := C)
  have : RelativeDimensionLE 1 (C ↘ Spec (.of K)) :=
    (relativeDimensionLE_iff_of_field _).mpr (Scheme.IsCurveOver.topologicalKrullDim_eq_one K).le
  have eq := eulerDegree_mul_finrank_cohomology_zero_trivial k K
    (isField_of_universallyClosed k (C ↘ Spec (.of k))) L
  rw [finrank_cohomology_zero_trivial_eq_one_of_surjective K const.2,
    Nat.cast_one, mul_one, deg] at eq
  have one : eulerDegree K L = -1 := by
    apply mul_left_cancel₀ (show (finrank k (Cohomology
      (InvertibleSheaf.trivial C).obj 0) : ℤ) ≠ 0 by omega)
    rw [← eq, mul_neg_one]
  obtain ⟨M, rep⟩ := mk_surjective L⁻¹
  obtain ⟨D, ⟨iso⟩⟩ := SchemeWeilDivisor.exists_nonempty_iso_sheaf hdim M
  have d : SchemeWeilDivisor.relativeDegree (C ↘ Spec (.of K)) D = 1 := by
    rw [← InvertibleSheaf.eulerDegree_eq_relativeDegree K hdim iso, ← eulerDegree_mk,
      rep, eulerDegree_inv_of_isIntegral, one, neg_neg]
  rw [Scheme.genus_def] at hg
  have : Subsingleton (Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    Module.finrank_zero_iff.mp hg
  obtain ⟨e, over⟩ := C.exists_iso_projectiveLine_of_genus_eq_zero_of_divisor_degree_eq_one
    (exact_constants const) (Module.finrank_zero_of_subsingleton) d
  refine ⟨K, field, e.symm, ?_⟩
  have comp : e.inv ≫ C ↘ Spec (.of K) = projectiveLine K ↘ Spec (.of K) := by
    rw [← show e.hom ≫ projectiveLine K ↘ Spec (.of K) = C ↘ Spec (.of K) from
      HomIsOver.comp_over, Iso.inv_hom_id_assoc]
  exact (eulerDegree_pullback_of_isIso e.inv comp L).trans one

end Surfaces.Red.Curve

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The numerical and geometric definitions agree, including over imperfect fields. -/
theorem first_kind_iff (h : RegularSurface k X) (i : CodimensionOnePoint X) :
    (prime i).IsExceptionalCurveOfFirstKind ↔
      curveGenus k i = 0 ∧ h.entry i i = -weight k i := by
  let _ := curveOver k i
  have := h.prime_curve i
  refine ⟨fun he ↦ ⟨he.finrank_cohomology_one_trivial_eq_zero k, exceptional_self h i he⟩, ?_⟩
  rintro ⟨hg, deg⟩
  let L := (LineBundleClass.mk (h.cartier i).toInvertibleSheaf)⁻¹
  rw [entry, intersectionNumber_def] at deg
  have neg := deg.trans_lt (neg_neg_of_pos (h.weight_positive i))
  obtain ⟨K, field, e, eq⟩ := Curve.line_of_degree (k := k) (pullback (prime i).subschemeι L)
    ((Scheme.genus_def k _).trans hg) neg deg
  apply Scheme.IdealSheafData.isExceptionalCurveOfFirstKind_iff_intersectionNumber.mpr
  refine ⟨h.cartier i, K, field, e, ?_⟩
  rw [intersectionNumber_def, ← pullback_comp]
  exact eq

end Surfaces.Red.RegularSurface
