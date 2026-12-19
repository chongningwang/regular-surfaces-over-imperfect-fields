/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Pencils.LocalizePicard
public import TauCeti.RingTheory.RegularLocalRing.Normal

/-! # An affine pencil and its generic fiber -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace Surfaces.Red.Kummer

universe u

open Polynomial

variable (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- The nonzero polynomials in the parameter. -/
@[expose] def denominators (t : A) : Submonoid A :=
  (nonZeroDivisors k[X]).map (aeval t).toRingHom

/-- The generic fiber of the map to the affine line with coordinate t. -/
abbrev GenericRing (t : A) := Localization (denominators k t)

/-- Outside a finite set the fibers are integral or empty. -/
@[expose] def GoodPencil (t : A) : Prop :=
  Transcendental k t ∧ ∃ s : Set k, s.Finite ∧
    ∀ a ∉ s, Prime (t - algebraMap k A a) ∨ IsUnit (t - algebraMap k A a)

variable {k} {t : A}

theorem pencil_ne_zero (ht : Transcendental k t) (a : k) : t - algebraMap k A a ≠ 0 := by
  intro h
  have zero : aeval t (X - C a) = 0 := by rw [map_sub, aeval_X, aeval_C, h]
  exact (X_sub_C_ne_zero a) (transcendental_iff.mp ht _ zero)

theorem denominators_le [IsDomain A] (ht : Transcendental k t) :
    denominators k t ≤ nonZeroDivisors A := by
  rintro _ ⟨p, hp, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero fun h ↦
    (mem_nonZeroDivisors_iff_ne_zero.mp hp) (transcendental_iff.mp ht p h)

variable [IsAlgClosed k]

/-- Over an algebraically closed base a prime meeting the denominators lies
in a closed fiber. The quotient by the prime need not be a field. -/
theorem vertical_parameter (P : Ideal A) [P.IsPrime]
    (meet : ¬ Disjoint (denominators k t : Set A) (P : Set A)) :
    ∃ a : k, t - algebraMap k A a ∈ P := by
  obtain ⟨_, ⟨p, hp, rfl⟩, mem⟩ := Set.not_disjoint_iff.mp meet
  let f := Ideal.Quotient.mkₐ k P
  have alg : IsAlgebraic k (f t) := by
    refine ⟨p, mem_nonZeroDivisors_iff_ne_zero.mp hp, ?_⟩
    rw [aeval_algHom_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr mem
  let B := Algebra.adjoin k {f t}
  have : Module.Finite k B := Algebra.finite_adjoin_simple_of_isIntegral alg.isIntegral
  let z : B := ⟨f t, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  obtain ⟨a, eq⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2 z
  refine ⟨a, Ideal.Quotient.eq.mp ?_⟩
  exact (congrArg Subtype.val eq).symm.trans (f.commutes a).symm

theorem GoodPencil.exceptional (ht : GoodPencil k t) : FiniteExceptional (denominators k t) := by
  obtain ⟨tr, s, fs, good⟩ := ht
  refine ⟨(fun a ↦ t - algebraMap k A a) '' s, fs.image _, ?_, ?_⟩
  · rintro _ ⟨a, _, rfl⟩
    exact pencil_ne_zero tr a
  · intro P hp _ meet
    obtain ⟨a, ha⟩ := vertical_parameter P meet
    refine ⟨_, ha, ?_⟩
    by_cases bad : a ∈ s
    · exact Or.inl ⟨a, bad, rfl⟩
    exact Or.inr ((good a bad).resolve_right fun unit ↦ P.notMem_of_isUnit unit ha)

theorem GoodPencil.finite_iff [IsDomain A] [IsRegularRing A] (ht : GoodPencil k t)
    (dim : topologicalKrullDim (Spec (.of A)) ≤ 2) :
    Finite (CommRing.Pic A ⧸ (powMonoidHom (α := CommRing.Pic A) 2).range) ↔
      Finite (CommRing.Pic (GenericRing k t) ⧸
        (powMonoidHom (α := CommRing.Pic (GenericRing k t)) 2).range) :=
  finite_picard_iff_localization dim _ (denominators_le ht.1) ht.exceptional

variable [Algebra.FiniteType k A]

omit [IsAlgClosed k] in
/-- The coordinate ring of the generic fiber is of finite type over k(t). -/
theorem generic_finite_type (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A]
    (t : A) : ∃ f : FractionRing k[X] →+* GenericRing k t, f.FiniteType ∧
      ∀ p : k[X], f (algebraMap k[X] (FractionRing k[X]) p) =
        algebraMap A (GenericRing k t) (aeval t p) := by
  let f : k[X] →+* A := (aeval t).toRingHom
  have ft : f.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := C)
    have eq : f.comp C = algebraMap k A := RingHom.ext (aeval_C t)
    rw [eq, RingHom.finiteType_algebraMap]
    infer_instance
  have : IsLocalization ((nonZeroDivisors k[X]).map f) (GenericRing k t) :=
    inferInstanceAs (IsLocalization (denominators k t) (Localization (denominators k t)))
  refine ⟨_, RingHom.finiteType_localizationPreserves f (nonZeroDivisors k[X])
    (FractionRing k[X]) (GenericRing k t) ft, fun p ↦ ?_⟩
  exact DFunLike.congr_fun (IsLocalization.map_comp (S := FractionRing k[X])
    (Q := GenericRing k t) (g := f) (Submonoid.le_comap_map (nonZeroDivisors k[X]))) p

/-- A maximal ideal has a closed value of the parameter. It cannot survive
in the generic fiber. -/
theorem generic_under_not_maximal (Q : Ideal (GenericRing k t)) [Q.IsPrime] :
    ¬ (Q.under A).IsMaximal := by
  intro max
  let P := Q.under A
  let := Ideal.Quotient.field P
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ P)
  obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2
    (Ideal.Quotient.mk P t)
  have mem : t - algebraMap k A a ∈ P := Ideal.Quotient.eq.mp ha.symm
  have d : t - algebraMap k A a ∈ denominators k t :=
    ⟨X - C a, mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero a), by
      change aeval t _ = _
      rw [map_sub, aeval_X, aeval_C]⟩
  exact Q.notMem_of_isUnit (IsLocalization.map_units _ (show denominators k t from ⟨_, d⟩)) mem

theorem generic_dimension (t : A) (dim : ringKrullDim A ≤ 2) :
    Ring.KrullDimLE 1 (GenericRing k t) := by
  rw [Ring.krullDimLE_iff, ringKrullDim_le_iff_height_le]
  intro Q hQ
  obtain ⟨P, max, le⟩ := (Q.under A).exists_le_maximal Ideal.IsPrime.ne_top'
  have lt : Q.under A < P := lt_of_le_of_ne le fun e ↦
    generic_under_not_maximal Q (e.symm ▸ max)
  have bound : P.height ≤ 2 :=
    WithBot.coe_le_coe.mp ((ringKrullDim_le_iff_height_le _).mp dim max.isPrime)
  rw [← IsLocalization.height_under (denominators k t)]
  have add := (Ideal.height_add_one_le_of_lt_of_isPrime lt).trans bound
  exact WithBot.coe_le_coe.mpr
    ((ENat.add_le_add_iff_right (by decide : (1 : ℕ∞) ≠ ⊤)).mp add)

theorem generic_dedekind [IsDomain A] [IsRegularRing A] (ht : Transcendental k t)
    (dim : ringKrullDim A ≤ 2) : IsDedekindDomain (GenericRing k t) := by
  have := IsLocalization.isDomain_localization (denominators_le ht)
  have d := generic_dimension (k := k) t dim
  have : Ring.DimensionLEOne (GenericRing k t) :=
    ⟨fun {I} ↦ Ring.krullDimLE_one_iff_of_noZeroDivisors.mp d I⟩
  apply (isDedekindDomain_iff (GenericRing k t) (FractionRing (GenericRing k t))).mpr
  exact ⟨inferInstance, inferInstance, inferInstance, fun {_} h ↦
    IsIntegrallyClosed.isIntegral_iff.mp h⟩

end Surfaces.Red.Kummer
