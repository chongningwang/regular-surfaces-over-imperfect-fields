/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveGenus
public import Surfaces.Red.Models.Bounds.SmallRank
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # Normalization in genus one

Nonconstant maps to a para-abelian variety rule out genus zero
on the normalization. Divisibility by the degree of the constants
then rules out a change of constants.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules Module

variable {k F : Type u} [Field k] [Field F] {C P : Scheme.{u}} {π : P ⟶ Spec (.of k)}
  [C.Over (Spec (.of F))]

theorem exact_of_h0_one [Nonempty C]
    (one : finrank F (Cohomology (InvertibleSheaf.trivial C).obj 0) = 1) :
    Function.Surjective (baseRingToGlobalSections F C) := by
  let _ : Nonempty (⊤ : C.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
  let M : C.Modules := SheafOfModules.unit C.ringCatSheaf
  rw [InvertibleSheaf.trivial_obj, finrank_cohomology_congr (X := C) F
    (TauCeti.SheafOfModules.freePUnitIsoUnit _) 0, finrank_cohomology_zero_eq_finrank_globalSections
    F M] at one
  let _ : Module F Γ(C, ⊤) := globalSectionsBaseModule F C M
  change finrank F Γ(C, ⊤) = 1 at one
  intro s
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' (1 : Γ(C, ⊤)) one_ne_zero).mp one s
  refine ⟨a, ?_⟩
  calc
    baseRingToGlobalSections F C a =
        baseRingToGlobalSections F C a • (1 : Γ(C, ⊤)) := by rw [smul_eq_mul, mul_one]
    _ = a • (1 : Γ(C, ⊤)) := (base_smul_globalSections F C M a (1 : Γ(C, ⊤))).symm
    _ = s := ha

variable [C.IsCurveOver F]

theorem ParaAbelian.genus_one_regular (pa : ParaAbelian k π)
    (v : Spec (.of F) ⟶ Spec (.of k)) {a : C ⟶ P}
    (over : a ≫ π = (C ↘ Spec (.of F)) ≫ v) (nc : ¬ (Set.range a).Subsingleton)
    (one : Scheme.genus F C = 1) : TauCeti.AlgebraicGeometry.IsRegular C := by
  let N := (C.fromSpecStalk (genericPoint C)).normalization
  let b : N ⟶ C := (C.fromSpecStalk (genericPoint C)).fromNormalization
  let _ : N.Over (Spec (.of F)) := ⟨b ≫ C ↘ Spec (.of F)⟩
  have : b.IsOver (Spec (.of F)) := ⟨rfl⟩
  have : IsFinite b :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (C ↘ Spec (.of F))
  have := Scheme.IsCurveOver.isNoetherian F C
  have : N.IsCurveOver F := Scheme.IsCurveOver.of_isModification F b
  have le := Scheme.genus_le_of_isModification F b
  have zero : Scheme.genus F N ≠ 0 := fun eq ↦ nc ((range_comp_subsingleton b a).mp
    (pa.genus_zero v (by rw [Category.assoc, over, ← Category.assoc]; rfl) eq))
  have gen : Scheme.genus F N = 1 := by omega
  have div := finrank_cohomology_zero_trivial_dvd_finrank_cohomology F
    (isField_of_universallyClosed F (N ↘ Spec (.of F)))
    (InvertibleSheaf.trivial N).obj 1
  rw [← Scheme.genus_def, gen] at div
  exact (Scheme.IsCurveOver.isRegular_iff_genus_eq_genus_normalization F
    (exact_of_h0_one (Nat.eq_one_of_dvd_one div))).mpr (one.trans gen.symm)

end Surfaces.Eff
