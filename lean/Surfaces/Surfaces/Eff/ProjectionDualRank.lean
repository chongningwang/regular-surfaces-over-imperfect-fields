/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalFinite
public import TauCeti.RingTheory.PicardGroup.RankOne
public import Mathlib.LinearAlgebra.Dimension.Domain
public import TauCeti.RingTheory.Localization.Module

/-! # Rank of the dual of a finite extension of domains -/

public section

open Module TensorProduct Surfaces.Eff.Coextension

namespace Surfaces.Eff.CanonicalExistence

universe u

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [IsDomain A] [IsNoetherianRing A] [Module.Finite A B]

/-- Localize the dual at the generic point. No freeness of B over A is needed. -/
theorem dual_finrank : finrank A (B →ₗ[A] A) = finrank A B := by
  have := Module.finitePresentation_of_finite A B
  let S := nonZeroDivisors A
  let K := Localization S
  let V := LocalizedModule S B
  let f := LocalizedModule.mkLinearMap S B
  let g := IsLocalizedModule.mapExtendScalars S f (Algebra.linearMap A K) K
  have : Module.Finite K V := Module.Finite.of_isLocalizedModule S f
  exact (IsLocalizedModule.isBaseChange S K g).finrank_eq.symm.trans
    ((Module.finrank_linearMap_self K K V).trans (IsLocalizedModule.isBaseChange S K f).finrank_eq)

attribute [local instance low] action tower

variable [IsDomain B] [FaithfulSMul A B]

theorem dual_rank_one : finrank B (B →ₗ[A] A) = 1 := by
  have pos : 0 < finrank A B := Module.finrank_pos
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [Algebra.IsAlgebraic.finrank_mul_finrank A B (B →ₗ[A] A), dual_finrank, mul_one]

theorem dualLine_iff_projective :
    DualLine A B (algebraMap A B) ↔ Module.Projective B (B →ₗ[A] A) := by
  unfold DualLine
  rw [toAlgebra_algebraMap]
  change Module.Invertible B (B →ₗ[A] A) ↔ _
  rw [Module.invertible_iff_rankAtStalk_eq_one]
  refine ⟨fun h ↦ h.2.1, fun h ↦ ?_⟩
  have := Module.Finite.of_restrictScalars_finite A B (B →ₗ[A] A)
  refine ⟨this, h, fun p ↦ ?_⟩
  rw [Module.rankAtStalk_eq, p.asIdeal.finrank_fiber_eq_finrank, dual_rank_one]

end Surfaces.Eff.CanonicalExistence
