/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.DVR
public import Surfaces.Red.Frobenius.Charts

/-! # Local p-bases of the normalized reduced base change -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Canonical

universe u

variable {A B E L : Type u} [CommRing A] [CommRing B] [Algebra A B] {p n : ℕ}

/-- Localizing introduces no new generators because the p-th powers of denominators
are already units downstairs. -/
theorem finite [IsLocalHom (algebraMap A B)] [Algebra.EssFiniteType A B]
    (hp : 0 < p) (ht : Frobenius.HeightOne p (algebraMap A B)) : Module.Finite A B := by
  obtain ⟨s, hs⟩ := (Algebra.essFiniteType_iff A B).mp inferInstance
  have := ht.integral hp
  have : Algebra.FiniteType A B := by
    refine ⟨s, top_unique ?_⟩
    intro b _
    obtain ⟨t, mem, unit, prod⟩ := hs b
    obtain ⟨a, ha⟩ := ht t
    have u := isUnit_of_map_unit (algebraMap A B) a (ha.symm ▸ unit.pow p)
    obtain ⟨c, hc⟩ := u.exists_right_inv
    have eq : b * t * t ^ (p - 1) * algebraMap A B c = b := by
      rw [mul_assoc b, ← pow_succ', Nat.sub_add_cancel hp, ← ha, mul_assoc, ← map_mul, hc,
        map_one, mul_one]
    rw [← eq]
    let U := Algebra.adjoin A (s : Set B)
    exact U.mul_mem (U.mul_mem prod (U.pow_mem mem _)) (U.algebraMap_mem _)
  exact Algebra.IsIntegral.finite

variable [Field E] [Field L] [Algebra A E] [Algebra B L] [Algebra A L] [Algebra E L]
  [IsScalarTower A B L] [IsScalarTower A E L] [IsFractionRing B L]

theorem lift_adjoin [Algebra.IsAlgebraic E L] {x : Fin n → B}
    (gen : Algebra.adjoin A (Set.range x) = ⊤) :
    let y := algebraMap B L ∘ x
    Generates E (algebraMap B L).range y ∧ Algebra.adjoin E (Set.range y) = ⊤ := by
  intro y
  let S := (algebraMap B L).range
  let T := (S : Set L) ∩ Set.range (algebraMap E L) ∪ Set.range y
  have loc : Generates E S y := by
    refine le_antisymm (Subring.closure_le.mpr ?_) ?_
    · rintro _ (⟨h, -⟩ | ⟨i, rfl⟩)
      · exact h
      · exact ⟨x i, rfl⟩
    rintro _ ⟨b, rfl⟩
    have mem : b ∈ Algebra.adjoin A (Set.range x) := by rw [gen]; trivial
    change algebraMap B L b ∈ Subring.closure T
    induction mem using Algebra.adjoin_induction with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)
    | algebraMap a =>
      refine Subring.subset_closure (Or.inl ⟨⟨_, rfl⟩, algebraMap A E a, ?_⟩)
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  refine ⟨loc, ?_⟩
  rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z)]
  let F := IntermediateField.adjoin E (Set.range y)
  have le : S ≤ F.toSubfield.toSubring := by
    rw [← loc]
    apply Subring.closure_le.mpr
    rintro _ (⟨_, a, rfl⟩ | h)
    · exact F.algebraMap_mem a
    · exact IntermediateField.subset_adjoin _ _ h
  apply top_unique
  intro z _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective B z
  exact F.div_mem (le ⟨a, rfl⟩) (le ⟨b, rfl⟩)

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X]
  [IsNoetherian Y] [IsNormalScheme X] [IsNormalScheme Y]

theorem local_bases (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType f]
    [ExpChar X.functionField p] (hp : 1 < p)
    (height : ∀ t, Frobenius.HeightOne p (f.stalkMap t).hom) :
    let _ := f.functionFieldMap.hom.toAlgebra
    Module.finrank X.functionField Y.functionField = p ^ n →
      LocalBases X.functionField Y (Fin n) := by
  intro alg dim t
  let A := X.presheaf.stalk (f t)
  let B := Y.presheaf.stalk (t : Y)
  let _ := (f.stalkMap t).hom.toAlgebra
  have : IsLocalHom (algebraMap A B) := f.toLRSHom.prop _
  have faithful : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr (f.stalkMap_injective_of_isDominant t)
  have : Algebra.EssFiniteType A B :=
    RingHom.essFiniteType_algebraMap.mp (LocallyOfFiniteType.stalkMap f t)
  have ht : Frobenius.HeightOne p (algebraMap A B) := height t
  have := finite (by omega) ht
  have hdim : Order.coheight (f t) = 1 := by
    have eq := TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := A) (S := B)
    rw [ringKrullDim_stalk_eq_coheight, t.property, ringKrullDim_stalk_eq_coheight] at eq
    exact WithBot.coe_injective eq.symm
  have := IsNormalScheme.isDiscreteValuationRing_stalk (f t) hdim
  have := IsNormalScheme.isDiscreteValuationRing_stalk t.val t.property
  have := (algebraMap A X.functionField).expChar (IsFractionRing.injective _ _) p
  let _ := ((algebraMap B Y.functionField).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B Y.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A X.functionField Y.functionField :=
    .of_algebraMap_eq fun a ↦ (f.functionFieldMap_algebraMap_stalk t a).symm
  have : FiniteDimensional X.functionField Y.functionField :=
    Module.finite_of_finrank_pos (dim.symm ▸ pow_pos (by omega) _)
  rw [IsFractionRing.finrank_eq A X.functionField B Y.functionField] at dim
  obtain ⟨x, gen⟩ := dvr_generators hp ht dim
  exact ⟨_, lift_adjoin (E := X.functionField) (L := Y.functionField) gen⟩

end Surfaces.Red.Canonical
