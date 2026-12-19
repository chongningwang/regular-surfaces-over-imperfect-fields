/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Spread
public import TauCeti.AlgebraicGeometry.Normalization.Modification

/-! # Detecting failure of geometric normality over a finite height-one extension

In the reduced case descend the finite normalization as a modification.
If the target at that stage were normal the descended modification, and
hence its base change, would already be an isomorphism.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

variable {k K : Type u} [Field k] [Field K] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ}

theorem finite_nonnormal_change [Algebra k K] [IsProper (X ↘ Spec (.of k))] (hp : 0 < p)
    (base : Frobenius.HeightOne p (algebraMap k K))
    (int : IsIntegral (Extend k K X)) (bad : ¬ IsNormalScheme (Extend k K X)) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F),
      FiniteDimensional k F ∧ Frobenius.HeightOne p (algebraMap k F) ∧
        IsIntegral (Extend k F X) ∧ ¬ IsNormalScheme (Extend k F X) := by
  have := base.integral hp
  let R := Extend k K X
  let b := Extend.base k K X
  have : IsProper b := MorphismProperty.of_isPullback (Extend.square k K X) inferInstance
  have := isNoetherian_of_finiteType b
  let j := R.fromSpecStalk (genericPoint R)
  have : IsFinite j.fromNormalization :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType b
  obtain ⟨s, S, Y, v, g, μ, β, y, -, sq, bg, mv⟩ :=
    FieldLimit.exists_stage _ (Extend.square k K X) j.fromNormalization
  let F := FieldLimit.stage k K s
  have fd : FiniteDimensional k F :=
    IntermediateField.finiteDimensional_adjoin (fun _ _ ↦ Algebra.IsIntegral.isIntegral _)
  have ht : Frobenius.HeightOne p (algebraMap k F) := by
    intro z
    obtain ⟨a, ha⟩ := base z.val
    exact ⟨a, Subtype.ext ha⟩
  have : IsIntegralHom (Spec.algebraMap F K) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have : IsIntegralHom g := MorphismProperty.of_isPullback bg.flip inferInstance
  have : Flat g := MorphismProperty.of_isPullback bg.flip inferInstance
  have : Surjective g := MorphismProperty.of_isPullback bg.flip inferInstance
  have := FieldLimit.integral_descend g
  have ei : IsIntegral (Extend k F X) := FieldLimit.integral_descend sq.isoPullback.hom
  refine ⟨F, inferInstance, inferInstance, fd, ht, ei, fun normal ↦ bad ?_⟩
  have := FieldLimit.pull_integral mv
  have := FieldLimit.descend_modification mv
  have : IsFinite μ := MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) mv.flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance
  have : IsNormalScheme Y := IsNormalScheme.of_isOpenImmersion sq.isoPullback.hom
  have := IsModification.isIso_of_isFinite μ
  have := mv.isIso_snd_of_isIso
  have := isNormalScheme_normalization_of_field (K := R.functionField) j
  exact IsNormalScheme.of_isOpenImmersion (inv j.fromNormalization)

end Surfaces.Eff
