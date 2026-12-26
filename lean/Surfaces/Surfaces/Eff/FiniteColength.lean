/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.QuadraticTransform
public import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Nakayama

/-! # Removing the divisorial factor of a coordinate ideal -/

public section

open IsLocalRing

namespace Surfaces.Eff.QuadraticTransform

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

/-- Strip off principal height-one factors until only a finite-colength
ideal remains. The residual factor can be the unit ideal. -/
theorem finite_colength_factor (dim : ringKrullDim R ≤ 2) (I : Ideal R) (nz : I ≠ ⊥) :
    ∃ a : R, ∃ J : Ideal R, I = Ideal.span {a} * J ∧ IsArtinianRing (R ⧸ J) := by
  induction I using (IsNoetherian.wf (inferInstance : IsNoetherian R R)).induction with
  | ind I ih =>
    by_cases art : IsArtinianRing (R ⧸ I)
    · exact ⟨1, I, by simp, art⟩
    have proper : I ≠ ⊤ := by
      rintro rfl
      exact art inferInstance
    have ex : ∃ p : Ideal R, p.IsPrime ∧ I ≤ p ∧ p ≠ maximalIdeal R := by
      by_contra! all
      apply art
      apply quotient_artinian_of_mem_minimalPrimes_of_isLocalRing
      refine ⟨⟨inferInstance, le_maximalIdeal proper⟩, ?_⟩
      intro p hp _
      exact (all p hp.1 hp.2).ge
    obtain ⟨p, hp, le, ne⟩ := ex
    obtain ⟨a, e⟩ := (TauCeti.IsRegularLocalRing.isPrincipal_of_ne_maximalIdeal dim ne).principal
    let K := I.colon {a}
    have eq : I = p * K := by
      rw [e]
      apply le_antisymm
      · intro z hz
        have hz' := le hz
        rw [e, Ideal.mem_span_singleton] at hz'
        obtain ⟨w, rfl⟩ := hz'
        exact Ideal.mem_span_singleton_mul.mpr
          ⟨w, Submodule.mem_colon_singleton.mpr (by rw [smul_eq_mul, mul_comm]; exact hz), rfl⟩
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
      rw [mul_comm]
      exact Submodule.mem_colon_singleton.mp hw
    have lt : I < K := by
      refine lt_iff_le_not_ge.mpr ⟨eq.le.trans Ideal.mul_le_right, ?_⟩
      intro h
      apply nz
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson p _ (IsNoetherian.noetherian _)
      · exact eq.le.trans (mul_le_mul_right h p)
      rw [ringJacobson_eq_maximalIdeal]
      exact le_maximalIdeal hp.ne_top
    obtain ⟨b, J, eJ, hJ⟩ := ih K lt (ne_bot_of_gt lt)
    exact ⟨a * b, J, by rw [eq, e, eJ, ← mul_assoc, Ideal.span_singleton_mul_span_singleton], hJ⟩

end Surfaces.Eff.QuadraticTransform
