/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Sections
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-! # Prime support of total transforms -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass AlgebraicGeometry.Scheme.IdealSheafData

namespace Surfaces.Red.RegularSurface

universe u

variable {k l : Type u} [Field k] [Field l] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of l))]
  (h : RegularSurface k X) (r : RegularSurface l Y)

open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

theorem prime_contains (i j : CodimensionOnePoint X) :
    (i : X) ∈ (prime j).support ↔ i = j := by
  change (i : X) ∈ ((prime j).support : Set X) ↔ _
  rw [prime, coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk,
    ← specializes_iff_mem_closure, ← Scheme.le_iff_specializes]
  constructor
  · intro le
    by_cases rev : (j : X) ≤ i
    · exact Subtype.ext ((Scheme.le_iff_specializes.mp rev).antisymm
        (Scheme.le_iff_specializes.mp le)).eq
    have a := Order.coheight_add_one_le (lt_of_le_not_ge le rev)
    rw [i.property, j.property] at a
    norm_num at a
  · rintro rfl
    exact le_rfl

include h in
/-- On a regular surface a prime has positive coefficient in an effective
Cartier divisor exactly when its generic point lies in the support. -/
theorem coeff_support [IsIntegral X] [IsNoetherian X] {I : X.IdealSheafData}
    (eff : I.IsEffectiveCartier) (i : CodimensionOnePoint X) :
    eff.toCartierDivisor.toWeilDivisor i ≠ 0 ↔ (i : X) ∈ I.support := by
  classical
  have := h.regularScheme
  have := h.factorial
  let P (D : SchemeWeilDivisor X) := ∃ (J : X.IdealSheafData) (c : J.IsEffectiveCartier),
    c.toCartierDivisor.toWeilDivisor = D ∧ (D i ≠ 0 ↔ (i : X) ∈ J.support)
  have zero : P 0 := by
    refine ⟨⊤, isEffectiveCartier_top X, ?_, ?_⟩
    · rw [IsEffectiveCartier.toCartierDivisor_top, toWeilDivisor_eq_zero_iff]
    · simp only [Finsupp.coe_zero, Pi.zero_apply, ne_eq, not_true_eq_false, support_top,
        false_iff]
      exact fun m ↦ m
  have add {D E} (p : P D) (q : P E) : P (D + E) := by
    obtain ⟨J, c, rfl, hj⟩ := p
    obtain ⟨K, d, rfl, hk⟩ := q
    refine ⟨J * K, TauCeti.isEffectiveCartier_mul c d, ?_, ?_⟩
    · rw [IsEffectiveCartier.toCartierDivisor_mul c d, ← toWeilDivisorHom_apply, map_add,
        toWeilDivisorHom_apply, toWeilDivisorHom_apply]
    have l : 0 ≤ c.toCartierDivisor.toWeilDivisor i :=
      (isEffective_iff_toWeilDivisor_nonneg _).mp c.isEffective_toCartierDivisor i
    have m : 0 ≤ d.toCartierDivisor.toWeilDivisor i :=
      (isEffective_iff_toWeilDivisor_nonneg _).mp d.isEffective_toCartierDivisor i
    rw [Finsupp.add_apply, support_mul]
    change _ ↔ (i : X) ∈ J.support ∨ (i : X) ∈ K.support
    rw [← hj, ← hk]
    omega
  have one (t : CodimensionOnePoint X) : P (Finsupp.single t 1) := by
    refine ⟨prime t, h.cartier t, ?_, ?_⟩
    · rw [WeilDivisor.single_eq_zsmul_ofPoint, one_smul]
      exact toWeilDivisor_toCartierDivisor_vanishingIdeal_closure_singleton t
    · rw [prime_contains]
      simp [Finsupp.single_apply, eq_comm]
  have single (t : CodimensionOnePoint X) (n : ℕ) : P (Finsupp.single t (n : ℤ)) := by
    induction n with
    | zero => simpa using zero
    | succ n ih =>
      rw [Nat.cast_succ, Finsupp.single_add]
      exact add ih (one t)
  let D := eff.toCartierDivisor.toWeilDivisor
  have nn : 0 ≤ D := (isEffective_iff_toWeilDivisor_nonneg _).mp eff.isEffective_toCartierDivisor
  have sum (S : Finset (CodimensionOnePoint X)) : P (∑ t ∈ S, Finsupp.single t (D t)) := by
    induction S using Finset.induction_on with
    | empty => simpa using zero
    | @insert j S hj ih =>
      rw [Finset.sum_insert hj]
      have p := single j (D j).toNat
      rw [Int.toNat_of_nonneg (show 0 ≤ D j from nn j)] at p
      exact add p ih
  have result : P (D.sum Finsupp.single) := sum D.support
  rw [Finsupp.sum_single] at result
  obtain ⟨J, c, eq, mem⟩ := result
  rw [(c.toCartierDivisor_eq_iff eff).mp (toWeilDivisor_injective eq)] at mem
  exact mem

/-- The total transform of a prime is supported exactly on the primes
whose image lies in that curve. -/
theorem prime_transform (f : Y ⟶ X) [IsDominant f] (j : CodimensionOnePoint X) :
    ∃ D : SchemeWeilDivisor Y, r.line D = pullback f (h.line (Finsupp.single j 1)) ∧
      ∀ i : CodimensionOnePoint Y, D i ≠ 0 ↔ f i ∈ (prime j).support := by
  have := h.integral
  have := r.integral
  have := r.proper
  have := r.factorial
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of l))
  have outside : f (genericPoint Y) ∉ (prime j).support := by
    rw [f.genericPoint_eq_of_isDominant]
    intro mem
    change genericPoint X ∈ ((prime j).support : Set X) at mem
    rw [prime, coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk,
      ← specializes_iff_mem_closure] at mem
    have eq := (mem.antisymm (genericPoint_specializes _)).eq
    have one := j.property
    rw [eq, Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint] at one
    contradiction
  have c := (h.cartier j).comap_of_isIntegral f outside
  refine ⟨c.toCartierDivisor.toWeilDivisor, ?_, fun i ↦ ?_⟩
  · apply Additive.ofMul.injective
    rw [← r.line_compat, weilToLineBundleClassHom_toWeilDivisor,
      c.toLineBundleClass_toCartierDivisor, h.line_prime, pullback_inv,
      (h.cartier j).pullback_mk_toInvertibleSheaf c]
  · rw [r.coeff_support c, support_comap]
    rfl

end Surfaces.Red.RegularSurface
