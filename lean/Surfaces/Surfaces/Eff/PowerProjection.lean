/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PowerChart

/-! # A finite invariant projection to the projective line
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial
open TauCeti.AlgebraicGeometry.projectiveLine

noncomputable section

namespace Binary

variable {k : Type u} [Field k] (D : Binary k) (n : ℕ) (i : Fin 2)

theorem pow_glue :
    D.j 0 ≫ (D.powMap n 0).left ≫ polynomialChartι k 0 =
    D.j 1 ≫ (D.powMap n 1).left ≫ polynomialChartι k 1 := by
  have z (i : Fin 2) :
      D.j i ≫ (D.powMap n i).left ≫ polynomialChartι k i =
      polynomialPoint k (algebraMap k D.Overlap) i (D.inc i (D.x i) ^ n) := by
    have ee : (D.powMap n i).left ≫ polynomialChartι k i =
        polynomialPoint k (algebraMap k (D.Chart i)) i (D.x i ^ n) := by
      rw [polynomialPoint_def]
      rfl
    erw [ee, j, SpecMap_polynomialPoint]
    have eq : (D.inc i).toRingHom.comp (algebraMap k (D.Chart i)) = algebraMap k D.Overlap :=
      RingHom.ext fun r ↦ (D.inc i).commutes r
    rw [eq, map_pow]
    rfl
  rw [z, z, inc_x_zero, inc_x_one, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    inv_pow]
  exact polynomial_reciprocal _ 0 _

@[expose] def powerProjection : D.curve ⟶ projectiveLine k :=
  D.glue.desc _ _ (D.pow_glue n)

@[reassoc] theorem power_project :
    D.ι i ≫ D.powerProjection n = (D.powMap n i).left ≫ polynomialChartι k i := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact D.glue.inl_desc _ _ _
  · exact D.glue.inr_desc _ _ _

instance power_over : (D.powerProjection n).IsOver (Spec (.of k)) := by
  constructor
  apply D.cover.hom_ext
  intro i
  change D.ι i ≫ D.powerProjection n ≫ _ = _
  erw [← Category.assoc, power_project, Category.assoc, polynomialChartι_over]
  exact (Over.w (D.powMap n i)).trans (D.ι_over i).symm

variable [NeZero n]

theorem pow_chart_preimage (p : D.affine i) :
    D.powerProjection n (D.ι i p) ∈ Set.range (polynomialChartι k i.rev) ↔
      p ∈ Set.range (D.j i) := by
  erw [← Scheme.Hom.comp_apply, power_project, Scheme.Hom.comp_apply,
    polynomialChartι_mem_range_iff, D.range_j]
  change (aeval (R := k) (D.x i ^ n) X ∉ p.asIdeal) ↔ _
  rw [aeval_X, p.isPrime.pow_mem_iff_mem n (NeZero.pos n)]

theorem pow_preimage_chart (p : D.curve)
    (hp : D.powerProjection n p ∈ Set.range (polynomialChartι k i)) : p ∈ Set.range (D.ι i) := by
  obtain ⟨m, z, rfl⟩ := D.covered p
  by_cases e : m = i
  · subst i; exact ⟨z, rfl⟩
  have eq : m.rev = i := by revert e; fin_cases m <;> fin_cases i <;> decide
  subst i
  obtain ⟨w, rfl⟩ := (D.pow_chart_preimage n m z).mp hp
  exact ⟨D.j m.rev w, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, D.condition m]⟩

theorem pow_square : IsPullback (D.ι i) (D.powMap n i).left (D.powerProjection n)
    (polynomialChartι k i) := by
  have eq := D.power_project n i
  refine IsPullback.mk' eq (fun _ _ _ e _ ↦ (cancel_mono (D.ι i)).mp e) ?_
  intro T a b e
  have r : Set.range a ⊆ Set.range (D.ι i) := by
    rintro _ ⟨t, rfl⟩
    apply D.pow_preimage_chart n
    exact ⟨b t, congrArg (fun f : T ⟶ projectiveLine k ↦ f t) e.symm⟩
  refine ⟨IsOpenImmersion.lift _ _ r, IsOpenImmersion.lift_fac _ _ _, ?_⟩
  erw [← cancel_mono (polynomialChartι k i), Category.assoc, ← eq,
    ← Category.assoc, IsOpenImmersion.lift_fac, e]
  rfl

instance pow_finite : IsFinite (D.powerProjection n) := by
  apply IsZariskiLocalAtTarget.of_openCover (lineCover k)
  intro i
  change IsFinite (Limits.pullback.snd (D.powerProjection n) (polynomialChartι k i))
  erw [← MorphismProperty.cancel_left_of_respectsIso @IsFinite (D.pow_square n i).isoPullback.hom,
    (D.pow_square n i).isoPullback_hom_snd]
  exact D.powMap_finite n i

end Binary

end

end Surfaces.Eff
