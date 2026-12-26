/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ExceptionalLine
public import Surfaces.Eff.BlowupBound

/-! # Regularity along the exceptional fibre -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

namespace Surfaces.Eff.QuadraticTransform

universe u

private theorem regular_two {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (gen : ∃ a b : A, maximalIdeal A = Ideal.span {a,b})
    (lo : 2 ≤ ringKrullDim A) : IsRegularLocalRing A ∧ ringKrullDim A = 2 := by
  obtain ⟨a, b, e⟩ := gen
  have le : (maximalIdeal A).spanFinrank ≤ 2 := by
    rw [e]
    refine
      (Submodule.spanFinrank_span_le_ncard_of_finite ((Set.finite_singleton b).insert a)).trans ?_
    simpa using Set.ncard_insert_le a {b}
  have up : ((maximalIdeal A).spanFinrank : WithBot ℕ∞) ≤ 2 := by exact_mod_cast le
  exact ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le A (up.trans lo),
    le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal A).trans up) lo⟩

private theorem height_cases {B : Type*} [CommRing B] [IsNoetherianRing B] {u : B}
    (reg : IsRegular u) (prime : (Ideal.span {u}).IsPrime)
    (p : Ideal B) [p.IsPrime] (mem : u ∈ p) :
    (IsRegularLocalRing (Localization.AtPrime p) ∧ ringKrullDim (Localization.AtPrime p) = 1) ∨
      2 ≤ ringKrullDim (Localization.AtPrime p) := by
  have le : Ideal.span {u} ≤ p := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr mem)
  have ht := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    reg.mem_nonZeroDivisors (fun h ↦ prime.ne_top (Ideal.span_singleton_eq_top.mpr h))
  rcases le.eq_or_lt with e | lt
  · have height : p.height = 1 := e ▸ ht
    have gen : p.spanFinrank ≤ 1 := by
      rw [← e]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton u)).trans
        (by simp)
    have := p.isRegularLocalRing_localization_atPrime_of_spanFinrank_le_height
      (by rw [height]; exact_mod_cast gen)
    left
    refine ⟨this, ?_⟩
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, height, WithBot.coe_one]
  right
  have h := Ideal.height_strict_mono_of_isPrime lt
  rw [ht] at h
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
  have hh := Order.succ_le_of_lt h
  rw [Order.succ_eq_add_one, one_add_one_eq_two] at hh
  simpa only [← one_add_one_eq_two, WithBot.coe_add, WithBot.coe_one] using
    (WithBot.coe_le_coe.mpr hh)

theorem regular_chart {R : Type u} [CommRing R] [IsRegularLocalRing R] {x y : R}
    (dim : ringKrullDim R = 2) (gen : maximalIdeal R = Ideal.span {x,y})
    (p : PrimeSpectrum (Chart x)) (mem : algebraMap R (Chart x) x ∈ p.asIdeal) :
    let A := Localization.AtPrime p.asIdeal
    IsRegularLocalRing A ∧ (ringKrullDim A = 1 ∨ ringKrullDim A = 2) := by
  have := chart_noetherian gen
  obtain ⟨e⟩ := exceptional_line dim gen
  have prime := (Ideal.Quotient.isDomain_iff_prime _).mp
    (Function.Injective.isDomain e.toRingHom e.injective)
  have reg := Ideal.isRegular_algebraMap_affineBlowup (I := maximalIdeal R)
    (a := x) (S := Localization.Away x)
  rcases height_cases reg prime _ mem with dvr | lo
  · exact ⟨dvr.1, Or.inl dvr.2⟩
  have h := regular_two (chart_parameters gen p mem) lo
  exact ⟨h.1, Or.inr h.2⟩

end Surfaces.Eff.QuadraticTransform
