/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.OrderScale
public import Surfaces.Eff.RulingRank

/-! # Pulling a divisor from a regular base curve

The order formula applies over singular and reducible fibers too.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.CartierDivisor

noncomputable abbrev baseDegree (k : Type u) [Field k] {B : Scheme.{u}} [B.Over (Spec (.of k))] :=
  SchemeWeilDivisor.relativeDegree (B ↘ Spec (.of k))

variable {k : Type u} [Field k] {X B : Scheme.{u}} [X.Over (Spec (.of k))]
  [B.Over (Spec (.of k))] [B.IsCurveOver k]

scoped instance ruling_noetherian {K : SchemeWeilDivisor X} (r : NegativeRuling k X K) :
    IsNoetherian r.B := Scheme.IsCurveOver.isNoetherian k r.B

theorem generic_or_closed (k : Type u) [Field k] {B : Scheme.{u}} [B.Over (Spec (.of k))]
    [B.IsCurveOver k] (x : B) : x = genericPoint B ∨ IsClosed {x} :=
  or_iff_not_imp_left.mpr
    (Scheme.isClosed_singleton_of_ne_genericPoint
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le)

variable [IsIntegral X] [IsNoetherian X] [IsNoetherian B]

structure CurvePull (h : RegularSurface k X) (g : X ⟶ B) [IsDominant g]
    (W : SchemeWeilDivisor B) (F : SchemeWeilDivisor X) : Prop where
  rep : ∃ M, h.line F = pullback g M ∧ eulerDegree k M = baseDegree k W
  horizontal : ∀ i : CodimensionOnePoint X, g i = genericPoint B → F i = 0
  special : ∀ (i : CodimensionOnePoint X) (j : CodimensionOnePoint B), g i = j →
    ∃ e : ℤ, 0 < e ∧ F i = e * W j ∧ ∀ z : B.functionField,
      X.ord (g.functionFieldMap.hom z) (i : X) = e * B.ord z (j : B)

theorem curve_pull [IsNormalScheme B] (h : RegularSurface k X) (g : X ⟶ B)
    [IsDominant g] (W : SchemeWeilDivisor B) : ∃ F, CurvePull h g W F := by
  have := h.regularScheme
  have := h.factorial
  have := TauCeti.AlgebraicGeometry.IsRegular.of_isNormalScheme_of_topologicalKrullDim_le_one
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := B) k).le
  have dim := Scheme.IsCurveOver.coheight_le_one (k := k) (X := B)
  have (x : B) : UniqueFactorizationMonoid (B.presheaf.stalk x) :=
    IsRegular.uniqueFactorizationMonoid_stalk x ((dim x).trans (by norm_num))
  have (t : CodimensionOnePoint B) : IsDiscreteValuationRing (B.presheaf.stalk (t : B)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨Q, rfl⟩ := toWeilDivisorHom_surjective W
  obtain ⟨P, line, orders⟩ := dominant_pullback g Q
  rw [toWeilDivisorHom_apply]
  refine ⟨P.toWeilDivisor, ⟨Q.toLineBundleClass, Additive.ofMul.injective ?_, ?_⟩, ?_, ?_⟩
  · rw [← h.line_compat, weilToLineBundleClassHom_toWeilDivisor, line]
  · rw [eulerDegree_toLineBundleClass dim, relativeDegree_apply]
  · intro i hi
    obtain ⟨a, eq⟩ := exists_isLocalEquationAt Q (g i)
    rw [orders i a eq, order_generic g i hi]
  intro i j ij
  obtain ⟨a, eq⟩ := exists_isLocalEquationAt Q (g i)
  obtain ⟨e, pos, scale⟩ := order_scale g i j ij
  refine ⟨e, pos, ?_, scale⟩
  rw [orders i a eq, scale, local_equation_ord Q j (u := a) (ij ▸ eq)]

namespace CurvePull

variable {h : RegularSurface k X} {g : X ⟶ B} [IsDominant g] {W : SchemeWeilDivisor B}
  {F : SchemeWeilDivisor X} (c : CurvePull h g W F)

include c

theorem effective (hw : ∀ j, 0 ≤ W j) (i) : 0 ≤ F i := by
  rcases generic_or_closed k (g i) with gen | cl
  · exact (c.horizontal i gen).ge
  obtain ⟨e, he, eq, _⟩ := c.special i ⟨_, closed_codim k cl⟩ rfl
  rw [eq]
  exact mul_nonneg he.le (hw _)

theorem projection (over : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k))
    (D : SchemeWeilDivisor X) : h.pairing D F = fiberDegree g D * baseDegree k W := by
  obtain ⟨M, eq, deg⟩ := c.rep
  rw [fiber_pairing h over eq, deg]

theorem vertical : fiberDegree g F = 0 := by
  apply fiberDegree_vertical
  intro i hi dom
  exact Finsupp.mem_support_iff.mp hi (c.horizontal i ((prime_dominant_iff g i).mp dom))

theorem nef (over : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k))
    (deg : 0 ≤ baseDegree k W) (i) : 0 ≤ row h i F := by
  change 0 ≤ h.pairing (primeDiv i) F
  rw [c.projection over, fiberDegree_prime]
  exact mul_nonneg (Int.natCast_nonneg _) deg

end CurvePull

end Surfaces.Eff
