/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.GenusOne
public import Surfaces.Eff.SimpleExtension

/-! # A genus-one curve remains regular under finite extensions

We break a finite extension into simple steps. After each step
normality is recovered from the nonconstant map.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules Module
open scoped IntermediateField

variable {k F : Type u} [Field k] [Field F] {C P : Scheme.{u}} {π : P ⟶ Spec (.of k)}
  [C.Over (Spec (.of F))] [C.IsCurveOver F]

theorem ParaAbelian.extend_one (pa : ParaAbelian k π)
    (v : Spec (.of F) ⟶ Spec (.of k)) {a : C ⟶ P}
    (over : a ≫ π = (C ↘ Spec (.of F)) ≫ v) (nc : ¬ (Set.range a).Subsingleton)
    (one : Scheme.genus F C = 1)
    (c : Function.Bijective (baseRingToGlobalSections F C))
    (L : Type u) [Field L] [Algebra F L] [IsIntegral (Extend F L C)] :
    let _ := Extend.over F L C
    ∃ _ : (Extend F L C).IsCurveOver L,
      Scheme.genus L (Extend F L C) = 1 ∧
      Function.Bijective (baseRingToGlobalSections L (Extend F L C)) ∧
      TauCeti.AlgebraicGeometry.IsRegular (Extend F L C) := by
  intro _
  let W := Extend F L C
  let g := Extend.fst F L C
  have sq : IsPullback g (W ↘ Spec (.of L)) (C ↘ Spec (.of F)) (Spec.algebraMap F L) :=
    Extend.square F L C
  have : IsProper (W ↘ Spec (.of L)) := MorphismProperty.of_isPullback sq inferInstance
  have : Surjective g := MorphismProperty.of_isPullback sq.flip inferInstance
  have : W.IsCurveOver L := ⟨(topologicalKrullDim_pullback_Spec_map_of_field (L := L) _).trans
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) F)⟩
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of F))
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of F))
  have g1 : Scheme.genus L W = 1 := (Scheme.genus_def L W).trans
    ((finrank_cohomology_trivial_eq_of_isPullback sq 1).trans
      ((Scheme.genus_def F C).symm.trans one))
  have := iso_of_exact c
  refine ⟨inferInstance, g1, exact_of_iso (isIso_app_pullback_snd_of_flat _ _ (fun _ ↦
    Scheme.Hom.isIso_app_of_isIso_appTop _ _) ⊤), ?_⟩
  exact pa.genus_one_regular (Spec.algebraMap F L ≫ v) (a := g ≫ a)
    (by rw [Category.assoc, over, ← Category.assoc, sq.w, Category.assoc])
    (mt (range_comp_subsingleton g a).mp nc) g1

theorem ParaAbelian.finite_extend_normal (pa : ParaAbelian k π)
    (v : Spec (.of F) ⟶ Spec (.of k)) {a : C ⟶ P}
    (over : a ≫ π = (C ↘ Spec (.of F)) ≫ v) (nc : ¬ (Set.range a).Subsingleton)
    (one : Scheme.genus F C = 1)
    (c : Function.Bijective (baseRingToGlobalSections F C))
    (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K]
    (n : ℕ) (size : finrank F K ≤ n) : IsNormalScheme (Extend F K C) := by
  induction n generalizing F C with
  | zero => exact (not_lt.mpr size finrank_pos).elim
  | succ n ih =>
    have := pa.genus_one_regular v over nc one
    have := Scheme.IsCurveOver.isNoetherian F C
    by_cases ht : (⊤ : IntermediateField F K) = ⊥
    · let b := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (0 : K))
        (top_unique (ht.le.trans bot_le))
      have := extend_integral_simple c b
      let _ := Extend.over F K C
      obtain ⟨curve, _, _, reg⟩ := pa.extend_one v over nc one c K
      have := Scheme.IsCurveOver.isNoetherian K (Extend F K C)
      infer_instance
    obtain ⟨x, -, h⟩ := Set.not_subset.mp
      (show ¬ Set.univ ⊆ ((⊥ : IntermediateField F K) : Set K) from
        fun sub ↦ ht (le_bot_iff.mp (fun y _ ↦ sub (Set.mem_univ y))))
    let B := F⟮x⟯
    have dim : finrank B K ≤ n := by
      have ne : finrank F B ≠ 1 :=
        mt IntermediateField.finrank_adjoin_simple_eq_one_iff.mp h
      have lt : finrank B K < finrank F K := by
        rw [← finrank_mul_finrank F B K]
        have pos := finrank_pos (R := F) (M := B)
        exact lt_mul_of_one_lt_left finrank_pos (by omega)
      omega
    let b : PowerBasis F B := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral x)
    have := extend_integral_simple c b
    let _ := Extend.over F B C
    obtain ⟨curve, g1, constB, _⟩ := pa.extend_one v over nc one c B
    let g := Extend.fst F B C
    have sq := Extend.square F B C
    have : Surjective g := MorphismProperty.of_isPullback sq.flip inferInstance
    have := ih (Spec.algebraMap F B ≫ v) (a := g ≫ a)
      (by rw [Category.assoc, over, ← Category.assoc, sq.w, Category.assoc]; rfl)
      (mt (range_comp_subsingleton g a).mp nc) g1 constB dim
    exact IsNormalScheme.of_isOpenImmersion (Extend.trans (F := F) (K := B) (C := C) K).inv

end Surfaces.Eff
