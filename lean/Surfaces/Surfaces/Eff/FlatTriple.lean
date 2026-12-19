/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.GenericIndependence
public import Surfaces.Eff.FlatDimension

/-! # Three independent sections fill the twist by a closed fiber

The linear map takes a family of functions on the base to a linear
combination of the three given sections. Equality of dimensions gives
surjectivity, and generic independence determines the coefficients.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Module

variable {k : Type u} [Field k] {ι : Type*} [Fintype ι]

section

variable {X B : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [X.Over (Spec (.of k))]
  [B.Over (Spec (.of k))] [B.IsCurveOver k] [IsNoetherian B]
  {g : X ⟶ B} [IsDominant g] {h : RegularSurface k X} {W : SchemeWeilDivisor B}
  {D F : SchemeWeilDivisor X} (c : CurvePull h g W F)

include c

theorem CurvePull.section {z : B.functionField} (s : InSystem W z) :
    InSystem F (g.functionFieldMap.hom z) := by
  intro nz i
  rcases generic_or_closed k (g i) with gen | cl
  · rw [order_generic g i gen, c.horizontal i gen, zero_add]
  obtain ⟨e, he, eq, scale⟩ := c.special i ⟨_, closed_codim k cl⟩ rfl
  rw [scale, eq, ← mul_add]
  exact mul_nonneg he.le (s ((map_ne_zero_iff _ g.functionFieldMap.hom.injective).mp nz) _)

theorem CurvePull.combination {x : ι → X.functionField} (sec : ∀ t, InSystem D (x t))
    {z : ι → B.functionField} (s : ∀ t, InSystem W (z t)) :
    InSystem (F + D) (genericSum g x z) := by
  have := h.regularScheme
  exact inSystem_iff.mpr fun i ↦ OrderGe.sum fun t _ ↦
    ((c.section (s t)).mul (sec t)).at_order i

end

namespace FlatRuling

variable {A : Model k} {r : NegativeRuling k A.X A.K} {D F : SchemeWeilDivisor A.X}
  {j : CodimensionOnePoint r.B} (a : FlatRuling A r) (eff : ∀ i, 0 ≤ D i)
  (num : NumTrivial k A.X (A.regular.line (A.K + D)))
  {x : ι → A.X.functionField} (sec : ∀ t, InSystem D (x t)) (lin : LinearIndependent k x)
  (three : Fintype.card ι = 3) (c : CurvePull A.regular r.g (primeDiv j) F)

include a eff num sec lin three c

theorem triple_spans {z : A.X.functionField} (s : InSystem (F + D) z) :
    ∃ v : ι → r.B.functionField, (∀ t, InSystem (primeDiv j) (v t)) ∧ genericSum r.g x v = z := by
  let V := systemSpace k (primeDiv j)
  let U := systemSpace k (F + D)
  have : Module.Finite k V := curve_system_finite _
  have : Module.Finite k U := surface_system_finite _ A.regular
  let incl : (ι → V) →ₗ[k] (ι → r.B.functionField) :=
    { toFun := fun v t ↦ v t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have inj : Function.Injective incl := fun v w e ↦ funext fun t ↦ Subtype.ext (congrFun e t)
  let l := ((sumMap r.base x).comp incl).codRestrict U (fun v ↦
    (mem_systemSpace k _).mpr (c.combination sec fun t ↦ (mem_systemSpace k _).mp (v t).property))
  have li : Function.Injective l := fun v w e ↦ inj (a.generic_injective eff (a.orthogonal num)
    sec lin three.le (congrArg Subtype.val e))
  have rank : finrank k (ι → V) = finrank k U := by
    rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, three, smul_eq_mul]
    have high : (finrank k U : ℤ) = 3 * baseDegree k (primeDiv j) := a.twist_dimension eff num c
    have low : (finrank k V : ℤ) = baseDegree k (primeDiv j) := a.sections_base j
    omega
  obtain ⟨v, eq⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp li
    ⟨z, (mem_systemSpace k _).mpr s⟩
  exact ⟨incl v, fun t ↦ (mem_systemSpace k _).mp (v t).property, congrArg Subtype.val eq⟩

theorem triple_coefficients {v : ι → r.B.functionField}
    (s : InSystem (F + D) (genericSum r.g x v)) (t : ι) : InSystem (primeDiv j) (v t) := by
  obtain ⟨u, good, eq⟩ := a.triple_spans eff num sec lin three c s
  have e : u = v := a.generic_injective eff (a.orthogonal num) sec lin three.le eq
  exact e ▸ good t

end FlatRuling

end Surfaces.Eff
