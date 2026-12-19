/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ProjectiveReciprocal

/-! # The projection of a binary cover to the projective line
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial CategoryTheory.Limits

noncomputable section

namespace Binary

variable {k : Type u} [Field k] (D : Binary k) (i : Fin 2)
open TauCeti.AlgebraicGeometry.projectiveLine

abbrev baseMap : D.affine i ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap k[X] (D.Chart i)))

abbrev onChart : D.affine i ⟶ projectiveLine k :=
  polynomialPoint k (algebraMap k (D.Chart i)) i (D.x i)

theorem onChart_eq : D.onChart i = D.baseMap i ≫ polynomialChartι k i := by
  rw [onChart, polynomialPoint_def]
  have e : eval₂RingHom (algebraMap k (D.Chart i)) (D.x i) = algebraMap k[X] _ :=
    RingHom.ext fun p ↦ D.x_eval i p
  rw [e]

theorem overlap_projection :
    D.j i ≫ D.onChart i =
      polynomialPoint k (algebraMap k D.Overlap) i (D.inc i (D.x i)) := by
  rw [j, onChart, SpecMap_polynomialPoint]
  have eq : (D.inc i).toRingHom.comp (algebraMap k (D.Chart i)) = algebraMap k D.Overlap :=
    RingHom.ext fun r ↦ (D.inc i).commutes r
  rw [eq]
  rfl

theorem agreement : D.j 0 ≫ D.onChart 0 = D.j 1 ≫ D.onChart 1 := by
  rw [overlap_projection, overlap_projection, inc_x_zero, inc_x_one]
  exact polynomial_reciprocal _ 0 D.u

@[expose] def projection : D.curve ⟶ projectiveLine k :=
  D.glue.desc _ _ D.agreement

@[reassoc] theorem project : D.ι i ≫ D.projection = D.onChart i := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact D.glue.inl_desc _ _ _
  · exact D.glue.inr_desc _ _ _

instance over : D.curve.Over (Spec (.of k)) :=
  ⟨D.projection ≫ (projectiveLine k ↘ Spec (.of k))⟩

theorem ι_over : D.ι i ≫ (D.curve ↘ Spec (.of k)) =
    Spec.map (CommRingCat.ofHom (algebraMap k (D.Chart i))) := by
  change D.ι i ≫ D.projection ≫ _ = _
  rw [← Category.assoc, D.project, onChart, polynomialPoint_over]

instance ι_isOver : (D.ι i).IsOver (Spec (.of k)) := ⟨D.ι_over i⟩

theorem chart_preimage (p : D.affine i) :
    D.projection (D.ι i p) ∈ Set.range (polynomialChartι k i.rev) ↔ p ∈ Set.range (D.j i) := by
  rw [← Scheme.Hom.comp_apply, D.project, D.onChart_eq, Scheme.Hom.comp_apply,
    polynomialChartι_mem_range_iff, D.range_j]
  rfl

theorem preimage_chart (p : D.curve)
    (hp : D.projection p ∈ Set.range (polynomialChartι k i)) : p ∈ Set.range (D.ι i) := by
  obtain ⟨m, z, rfl⟩ := D.covered p
  by_cases e : m = i
  · subst i; exact ⟨z, rfl⟩
  have eq : m.rev = i := by revert e; fin_cases m <;> fin_cases i <;> decide
  subst i
  obtain ⟨w, rfl⟩ := (D.chart_preimage m z).mp hp
  exact ⟨D.j m.rev w, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, D.condition m]⟩

theorem square : IsPullback (D.ι i) (D.baseMap i) D.projection (polynomialChartι k i) := by
  have eq := (D.project i).trans (D.onChart_eq i)
  refine IsPullback.mk' eq (fun _ _ _ e _ ↦ (cancel_mono (D.ι i)).mp e) ?_
  intro T a b e
  have r : Set.range a ⊆ Set.range (D.ι i) := by
    rintro _ ⟨t, rfl⟩
    apply D.preimage_chart
    exact ⟨b t, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, e]⟩
  refine ⟨IsOpenImmersion.lift _ _ r, IsOpenImmersion.lift_fac _ _ _, ?_⟩
  rw [← cancel_mono (polynomialChartι k i), Category.assoc, ← eq,
    ← Category.assoc, IsOpenImmersion.lift_fac, e]

end Binary

end

end Surfaces.Eff
