/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiberProjection
public import Surfaces.Eff.RationalCurves
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.GraphClosure
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine

/-! # A morphism to a proper scheme extends over a regular curve

The first projection of the graph closure is a proper modification.
For integral curves it is finite, hence an isomorphism when the
original curve is normal.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

variable {k : Type u} [Field k] {X V P : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k] [IsNormalScheme X]

theorem extend_curve_open {π : P ⟶ Spec (.of k)} [IsProper π]
    (U : X.Opens) (d : Dense (U : Set X)) (a : U.toScheme ⟶ P)
    (w : a ≫ π = U.ι ≫ X ↘ Spec (.of k)) :
    ∃ b : X ⟶ P, b ≫ π = X ↘ Spec (.of k) ∧ U.ι ≫ b = a := by
  have : Nonempty U := d.nonempty.to_subtype
  have := Scheme.IsCurveOver.isNoetherian k X
  let p := X ↘ Spec (.of k)
  let Y := graphClosure p π U a w
  let μ : Y ⟶ X := graphClosureFst p π U a w
  let f : Y ⟶ P := graphClosureSnd p π U a w
  have : IsModification μ := isModification_graphClosureFst d
  have : IsIntegral Y := inferInstanceAs (IsIntegral (opensGraph p π U a w).image)
  let _ : Y.Over (Spec (.of k)) := ⟨μ ≫ p⟩
  have : μ.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : Y.IsCurveOver k := Scheme.IsCurveOver.of_isModification k μ
  have : IsFinite μ := over_curve_finite (k := k) μ rfl
  have : IsIso μ := IsModification.isIso_of_isFinite μ
  refine ⟨inv μ ≫ f, ?_, ?_⟩
  · rw [Category.assoc, IsIso.inv_comp_eq]
    exact (graphClosureFst_comp p π U a w).symm
  · have h : toGraphClosure p π U a w ≫ μ = U.ι := toGraphClosure_graphClosureFst ..
    rw [← h, Category.assoc, IsIso.hom_inv_id_assoc]
    exact toGraphClosure_graphClosureSnd ..

theorem extend_curve {π : P ⟶ Spec (.of k)} [IsProper π]
    (j : V ⟶ X) [IsOpenImmersion j] [IsDominant j] (a : V ⟶ P)
    (w : a ≫ π = j ≫ X ↘ Spec (.of k)) :
    ∃ b : X ⟶ P, b ≫ π = X ↘ Spec (.of k) ∧ j ≫ b = a := by
  let U := j.opensRange
  have eq : Set.range U.ι = Set.range j := U.range_ι
  let r := IsOpenImmersion.lift j U.ι eq.le
  let i := IsOpenImmersion.lift U.ι j eq.ge
  have ir : i ≫ r = 𝟙 V := by
    rw [← cancel_mono j, Category.assoc, Category.id_comp]
    simp [i, r]
  have w' : (r ≫ a) ≫ π = U.ι ≫ X ↘ Spec (.of k) := by
    rw [Category.assoc, w, ← Category.assoc, IsOpenImmersion.lift_fac]
  obtain ⟨b, over, m⟩ := extend_curve_open U j.denseRange (r ≫ a) w'
  refine ⟨b, over, ?_⟩
  have ii : i ≫ U.ι = j := IsOpenImmersion.lift_fac ..
  rw [← ii, Category.assoc, m, ← Category.assoc, ir, Category.id_comp]

end Surfaces.Eff
