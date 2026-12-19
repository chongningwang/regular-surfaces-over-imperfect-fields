/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PrimeFiber

/-! # Functions with vertical poles

On the complement of the finitely many fibers with poles, the function
descends by the definition of a contraction. Pullback of its pole divisor
is determined coefficient by coefficient.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface WeilDivisor

variable {k : Type u} [Field k] {X B : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  {D P : SchemeWeilDivisor X} {z : X.functionField}

theorem function_divisor (x : X.functionField) :
    ∃ P : SchemeWeilDivisor X, ∀ i : CodimensionOnePoint X, P i = X.ord x (i : X) := by
  by_cases h : x = 0
  · exact ⟨0, by simp [h, Scheme.ord_zero]⟩
  let a := Additive.ofMul (Units.mk0 x h)
  refine ⟨(OrderSystem.ofScheme X).principalDivisor a, fun i ↦ ?_⟩
  change coeff _ _ = _
  rw [OrderSystem.coeff_principalDivisor, OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_apply]
  rfl

theorem InSystem.poles (sec : InSystem D z) (eff : ∀ i, 0 ≤ D i)
    (ord : ∀ i : CodimensionOnePoint X, P i = X.ord z (i : X)) : P⁻ ≤ D := by
  intro i
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, ord]
  refine sup_le ?_ (eff i)
  by_cases hz : z = 0
  · rw [hz, Scheme.ord_zero, Pi.zero_apply, neg_zero]
    exact eff i
  have := sec hz i
  omega

theorem section_of_poles (ord : ∀ i : CodimensionOnePoint X, P i = X.ord z (i : X)) :
    InSystem P⁻ z := by
  intro _ i
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, ord, Finsupp.zero_apply]
  omega

theorem contraction_function [IsNormalScheme X] [IsIntegral B] (g : X ⟶ B)
    [IsContraction g] (sec : InSystem D z)
    (vert : ∀ i ∈ D.support, IsClosed {g (i : X)} ∧ g i ≠ genericPoint B) :
    ∃ w : B.functionField, g.functionFieldMap.hom w = z := by
  let Z := ⋃ i : D.support, ({g (i.val : X)} : Set B)
  have hz : IsClosed Z := isClosed_iUnion_of_finite fun i ↦ (vert _ i.property).1
  let U : B.Opens := ⟨Zᶜ, hz.isOpen_compl⟩
  have hg : genericPoint B ∈ U := by
    intro mem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp mem
    exact (vert _ i.property).2 (Eq.symm hi)
  have : Nonempty U := ⟨_, hg⟩
  have reg (i : CodimensionOnePoint X) (hi : (i : X) ∈ g ⁻¹ᵁ U) : 0 ≤ X.ord z (i : X) := by
    by_cases e : z = 0
    · simp [e, Scheme.ord_zero]
    have zero : D i = 0 := Finsupp.notMem_support_iff.mp (fun h ↦
      hi (Set.mem_iUnion.mpr ⟨⟨i, h⟩, rfl⟩))
    simpa only [zero, add_zero] using sec e i
  obtain ⟨a, ha⟩ := Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isIntegrallyClosed
    (U := g ⁻¹ᵁ U) (fun _ _ ↦ inferInstance) reg
  obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso (g.app U)).2 a
  exact ⟨B.germToFunctionField U b, (congrArg (fun f ↦ f.hom b)
    (g.germToFunctionField_functionFieldMap U)).trans ha⟩

variable [X.Over (Spec (.of k))] [B.Over (Spec (.of k))] [B.IsCurveOver k]

theorem NegativeRuling.function {K : SchemeWeilDivisor X} (r : NegativeRuling k X K)
    (h : RegularSurface k X) (eff : ∀ i, 0 ≤ D i)
    (deg : fiberDegree r.g D = 0) (sec : InSystem D z) :
    ∃ w : r.B.functionField, r.g.functionFieldMap.hom w = z := by
  have := h.regularScheme
  apply contraction_function r.g sec
  intro i hi
  have cl := closed_of_fiberDegree_zero h r.base r.ample eff deg hi
  exact ⟨cl, fun e ↦ curve_generic_not_closed k (e ▸ cl)⟩

theorem CurvePull.poles [IsNoetherian B] {g : X ⟶ B} [IsDominant g] {h : RegularSurface k X}
    {Q : SchemeWeilDivisor B} {w : B.functionField} (c : CurvePull h g Q⁻ D)
    (wo : ∀ j : CodimensionOnePoint B, Q j = B.ord w (j : B))
    (zo : ∀ i : CodimensionOnePoint X, P i = X.ord (g.functionFieldMap.hom w) (i : X)) :
    D = P⁻ := by
  apply Finsupp.ext
  intro i
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, zo, Finsupp.zero_apply]
  rcases generic_or_closed k (g i) with gen | cl
  · rw [c.horizontal i gen, order_generic g i gen, neg_zero, sup_idem]
  obtain ⟨e, he, eq, scale⟩ := c.special i ⟨_, closed_codim k cl⟩ rfl
  rw [eq, negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, wo,
    scale, ← mul_neg, mul_max_of_nonneg _ _ he.le, mul_zero]

end Surfaces.Eff
