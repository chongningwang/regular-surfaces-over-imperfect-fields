/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Jacobian
public import Surfaces.Eff.ResolvedChange

/-! # Transport of the Jacobian to a resolution

Only nonexceptional primes enter this comparison. All prime
divisors meeting a clear section are of this form.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Canonical Modification RegularSurface

variable {L L' : Type u} [Field L] [Field L'] {n p : ℕ}

noncomputable def MultiDerivation.map (J : MultiDerivation L n)
    (e : L ≃+* L') : MultiDerivation L' n where
  value y := e (J (e.symm ∘ y))
  alt y i j ne eq := by rw [J.alt _ i j ne (congrArg e.symm eq), map_zero]
  add y i a b := by simp only [Function.comp_update, map_add, J.add]
  mul y i a b := by
    simp only [Function.comp_update, map_mul, J.mul, map_add, RingEquiv.apply_symm_apply]

variable {Y S : Scheme.{u}} [IsIntegral Y] [IsIntegral S] [IsNoetherian Y] [IsNoetherian S]
  [IsNormalScheme Y] [IsNormalScheme S] (μ : S ⟶ Y) [IsModification μ]

theorem mem_localRing_iff (t : CodimensionOnePoint Y) (z : Y.functionField) :
    z ∈ localRing t ↔ 0 ≤ Y.ord z (t : Y) := by
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  exact ⟨regular_order t, fun a ↦ Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg a⟩

local instance modification_iso : IsIso μ.functionFieldMap :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (Modification.bijective μ)

theorem JacobianOrder.strict {J : MultiDerivation Y.functionField n}
    {t : CodimensionOnePoint Y} {m : ℤ} (o : JacobianOrder J t m) :
    JacobianOrder (J.map (asIso μ.functionFieldMap).commRingCatIsoToRingEquiv)
      (strictPrime μ t) m := by
  let e := (asIso μ.functionFieldMap).commRingCatIsoToRingEquiv
  let j := strictPrime μ t
  have ord (x : Y.functionField) : S.ord (e x) (j : S) = Y.ord x (t : Y) := by
    have := IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
    obtain ⟨U, hu, iso⟩ := iso_near μ (t : Y)
    have im : μ (j : S) = (t : Y) := strictPrime_image μ t
    change S.ord (μ.functionFieldMap.hom x) (j : S) = _
    rw [ord_over_iso μ U (im.symm ▸ hu : μ (j : S) ∈ U), im]
  have loc (x : Y.functionField) : e x ∈ localRing j ↔ x ∈ localRing t := by
    rw [mem_localRing_iff, mem_localRing_iff, ord]
  constructor
  · intro y reg ne
    change e (J (e.symm ∘ y)) ≠ 0 at ne
    change -m ≤ S.ord (e (J (e.symm ∘ y))) (j : S)
    rw [ord]
    exact o.1 _ (fun i ↦ (loc _).mp (by simpa using reg i)) ((map_ne_zero_iff e e.injective).mp ne)
  obtain ⟨y, reg, ne, eq⟩ := o.2
  refine ⟨e ∘ y, fun i ↦ (loc _).mpr (reg i), ?_⟩
  have comp : J.map e (e ∘ y) = e (J y) := by
    change e (J (e.symm ∘ e ∘ y)) = _
    rw [show e.symm ∘ e ∘ y = y from funext fun i ↦ e.symm_apply_apply (y i)]
  rw [comp, ord]
  exact ⟨(map_ne_zero_iff e e.injective).mpr ne, eq⟩

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {ω : InvertibleSheaf X}

theorem ResolvedChange.jacobian [Fact p.Prime] [CharP k p] (m : ResolvedChange h p ω) :
    let _ := m.A.regular.integral
    let _ := m.A.regular.proper
    let _ := isNoetherian_of_finiteType (m.A.Y ↘ Spec (.of m.b.F))
    ∃ (n : ℕ) (J : MultiDerivation m.A.Y.functionField n),
      ∀ t : CodimensionOnePoint m.A.Y, ¬ IsClosed {m.A.σ (t : m.A.Y)} →
        JacobianOrder J t (strict m.A.σ m.D t) := by
  intro _ _ _
  have hp := (Fact.out (p := p.Prime)).one_lt
  have := h.integral
  have := h.regularScheme
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := m.A.regular.regularScheme
  have := expChar_of_injective_algebraMap (algebraMap k X.functionField).injective p
  let _ := m.b.f.functionFieldMap.hom.toAlgebra
  have := expChar_of_injective_algebraMap
    (algebraMap X.functionField m.b.Y.functionField).injective p
  obtain ⟨n, x, d⟩ := m.formula.determinant
  obtain ⟨J, j⟩ := d.jacobian hp m.b.generic (local_bases _ hp m.b.height d.dimension)
  refine ⟨n, J.map (asIso m.A.σ.functionFieldMap).commRingCatIsoToRingEquiv, fun t ne ↦ ?_⟩
  obtain ⟨i, rfl⟩ := of_not_not (mt (closed_of_not_strict m.A.σ
    (m.b.Y ↘ Spec (.of m.b.F)) m.A.regular.dimension t) ne)
  rw [strict_coeff]
  exact (j i).strict m.A.σ

end Surfaces.Eff
