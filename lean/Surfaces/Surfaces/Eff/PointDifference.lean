/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CuspParameters
public import Surfaces.Eff.FiberWeight
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PointSeparation
public import TauCeti.AlgebraicGeometry.RationalPoint.Degree

/-! # A nontrivial class of degree zero from two rational points
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open SchemeWeilDivisor

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

theorem point_difference [X.IsCurveOver k] [IsNormalScheme X] (gen : 0 < Scheme.genus k X)
    {s t : Spec (.of k) ⟶ X} (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (ht : t ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (ne : s (IsLocalRing.closedPoint k) ≠ t (IsLocalRing.closedPoint k)) :
    ∃ M : LineBundleClass X, eulerDegree k M = 0 ∧ M ≠ 1 := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have dim := Scheme.IsCurveOver.coheight_le_one (k := k) (X := X)
  have : Fact (∀ y : X, Order.coheight y ≤ 1) := ⟨dim⟩
  let _ : ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
    fun y ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ y.property
  let x : CodimensionOnePoint X := ⟨_, closed_codim k (isClosed_singleton_of_section hs)⟩
  let y : CodimensionOnePoint X := ⟨_, closed_codim k (isClosed_singleton_of_section ht)⟩
  have hk : IsIntegrallyClosedIn k X.functionField :=
    X.isIntegrallyClosedIn_functionField_of_section hs (x := (x : X)) rfl
  let A := toLineBundleClass dim (WeilDivisor.ofPoint x)
  let B := toLineBundleClass dim (WeilDivisor.ofPoint y)
  refine ⟨A / B, ?_, fun h ↦ ?_⟩
  · rw [div_eq_mul_inv, degree_mul, degree_inv, eulerDegree_toLineBundleClass,
      eulerDegree_toLineBundleClass, relativeDegree_ofPoint_of_section hs (x₀ := x) rfl,
      relativeDegree_ofPoint_of_section ht (x₀ := y) rfl, add_neg_cancel]
  · have e := (toLineBundleClass_eq_iff dim).mp (div_eq_one.mp h)
    have eq : x = y := eq_of_linearlyEquivalent_ofPoint_of_genus_pos k hk gen
      (residueDegree_eq_one_of_section hs _) e
    exact ne (congrArg Subtype.val eq)

end Surfaces.Eff
