/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveExtension
public import Surfaces.Eff.FiberProjection
public import Surfaces.Eff.FiniteWitness
public import Surfaces.Eff.DegreeZero

/-! # Height and genus drop for curves

A degree-zero line on a nonnormal integral genus-one curve becomes
trivial on its normalization. If the singularity appeared over an
extension of height one, this gives the exponent on the regular curve.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules

variable {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] {p : ℕ} {M : LineBundleClass X}

theorem extend_height [ExpChar k p] [Algebra k K] (ht : Frobenius.HeightOne p (algebraMap k K))
    (x : Extend k K X) : Frobenius.HeightOne p ((Extend.fst k K X).stalkMap x).hom := by
  let f := Extend.fst k K X
  obtain ⟨_, ⟨U, aff, rfl⟩, mem, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  let _ := Extend.over k K X
  have sq : IsPullback f (Extend k K X ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := Extend.square k K X
  have : IsAffineHom f := MorphismProperty.of_isPullback sq.flip inferInstance
  apply Frobenius.stalk f x mem (aff.preimage f)
  rw [Scheme.Hom.app_eq_appLE]
  exact Frobenius.height_pushout ht _ _ _
    (isPushout_baseRingToStructurePresheaf_app_of_flat sq aff.isCompact aff.isQuasiSeparated rfl)

variable [X.IsCurveOver k]

theorem curve_h0_positive (k : Type u) [Field k] (C : Scheme.{u}) [C.Over (Spec (.of k))]
    [C.IsCurveOver k] :
    0 < Module.finrank k (Cohomology (InvertibleSheaf.trivial C).obj 0) := by
  let _ : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, trivial⟩⟩
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    (X := C) (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le 0
  apply Nat.pos_of_ne_zero
  intro z
  have := Module.finrank_zero_iff.mp z
  have : Subsingleton (Cohomology (unit C) 0) :=
    (trivialCohomologyBaseLinearEquiv k C 0).symm.toEquiv.subsingleton
  have : Subsingleton Γ(unit C, ⊤) := (cohomologyZeroEquiv (unit C)).symm.injective.subsingleton
  exact one_ne_zero (show (1 : Γ(C, ⊤)) = 0 from @Subsingleton.elim Γ(unit C, ⊤) this _ _)

theorem trivial_of_genus_zero (gen : Scheme.genus k X = 0) (deg : eulerDegree k M = 0) :
    M = 1 := by
  obtain ⟨P, rfl⟩ := mk_surjective M
  have pos : 0 < Module.finrank k (Cohomology P.obj 0) := by
    rw [Scheme.genus_def] at gen
    rw [eulerDegree_mk, InvertibleSheaf.eulerDegree_eq_finrank_sub, gen] at deg
    have := curve_h0_positive k X
    omega
  rw [finrank_cohomology_zero_eq_finrank_globalSections] at pos
  have : Nontrivial Γ(P.obj, ⊤) := Module.nontrivial_of_finrank_pos pos
  obtain ⟨s, hs⟩ := exists_ne (0 : Γ(P.obj, ⊤))
  exact degree_zero_section deg s hs

theorem singular_genus_one (one : Scheme.genus k X = 1) (bad : ¬ IsNormalScheme X) :
    let N := (X.fromSpecStalk (genericPoint X)).normalization
    let ν : N ⟶ X := (X.fromSpecStalk (genericPoint X)).fromNormalization
    let _ : N.Over (Spec (.of k)) := ⟨ν ≫ X ↘ Spec (.of k)⟩
    let _ : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
    let _ : IsFinite ν :=
      isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
        (X ↘ Spec (.of k))
    let _ := Scheme.IsCurveOver.isNoetherian k X
    let _ : N.IsCurveOver k := Scheme.IsCurveOver.of_isModification k ν
    Scheme.genus k N = 0 := by
  intro N ν _ _ _ _ _
  have le := Scheme.genus_le_of_isModification k ν
  by_contra neg
  have gen : Scheme.genus k N = 1 := by omega
  have div := finrank_cohomology_zero_trivial_dvd_finrank_cohomology k
    (isField_of_universallyClosed k (N ↘ Spec (.of k))) (InvertibleSheaf.trivial N).obj 1
  rw [← Scheme.genus_def, gen] at div
  have := (Scheme.IsCurveOver.isRegular_iff_genus_eq_genus_normalization k
    (exact_of_h0_one (Nat.eq_one_of_dvd_one div))).mpr (one.trans gen.symm)
  exact bad inferInstance

end Surfaces.Eff
