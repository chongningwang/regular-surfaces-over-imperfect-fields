/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.ExceptionalCurves.Blocks
public import Surfaces.Red.Intersection.Resolution
public import Surfaces.Red.Models.Resolution.Lift

/-! # Lift data for the geometric strict transform -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Model

open RegularSurface Modification TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {k : Type u} [Field k] {A : Model k} {Z : Scheme.{u}}
  [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]

/-- The strict transform has zero coefficient on contracted primes. Only primes
in the support of the chosen moving divisor need an avoidance argument. -/
structure StrictLift (A : Model k) (σ : A.X ⟶ Z) [IsModification σ]
    (D M : SchemeWeilDivisor Z) where
  canonical : ∀ j, A.K (strictPrime σ j) = D j
  avoid : ∀ j ∈ M.support, ∃ H : SchemeWeilDivisor A.X, (∀ i, 0 ≤ H i) ∧
    H (strictPrime σ j) = 0 ∧ A.regular.pairing H = A.regular.pairing (strict σ M)
  minimal : A.NoExceptionalFirstKind σ

variable {σ : A.X ⟶ Z} [IsModification σ] {D M F : SchemeWeilDivisor Z}

/-- Build the numerical lift from the Cartier representative. The exceptional
difference, its blocks and vanishing of every pullback degree are derived here. -/
theorem StrictLift.lift (T : A.StrictLift σ D M)
    {l : Type u} [Field l] {X : Scheme.{u}} [X.Over (Spec (.of l))]
    (h : RegularSurface l X) (π : Z ⟶ X) [IsFinite π]
    {ω : InvertibleSheaf X} (zero : TestDegrees l X ω (· = 0)) (Q : Scheme.CartierDivisor Z)
    (rep : Q.toLineBundleClass = pullback π (LineBundleClass.mk ω))
    (multiples : Exceptional.CartierMultiples Z)
    (mov : 0 ≤ M) (ne : M ≠ 0) (fixed : 0 ≤ F) :
    Nonempty (A.Lift σ D M F Q.toWeilDivisor Q.toLineBundleClass) := by
  have := A.regular.proper
  have := A.regular.regularScheme
  have := isNoetherian_of_finiteType (A.X ↘ Spec (.of k))
  have := h.proper
  obtain ⟨E, coeff, cart⟩ := exceptional_part σ A.regular Q
  let U := A.K - strict σ D
  have exceptional (i) (hi : i ∈ (E - U).support) : IsClosed {σ (i : A.X)} := by
    apply closed_of_not_strict σ (π ≫ X ↘ Spec (.of l)) A.regular.dimension
    rintro ⟨j, rfl⟩
    apply Finsupp.mem_support_iff.mp hi
    simp only [U, Finsupp.sub_apply, coeff, strict_coeff, T.canonical, sub_self]
  refine ⟨⟨strict σ, U, E, (add_sub_cancel _ _).symm, cart, ?_,
    strict_effective σ mov, fun eq ↦ ne (strict_injective σ (eq.trans (map_zero _).symm)),
    ?_, strict_effective σ fixed, ?_⟩⟩
  · intro i
    rw [rep]
    exact h.resolution_degree A.regular π σ zero i
  · intro i
    by_cases hh : strict σ M i = 0
    · exact ⟨_, strict_effective σ mov, hh, rfl⟩
    have mem : i ∈ Set.range (strictPrime σ) :=
      by_contra fun miss ↦ hh (strict_zero σ M i miss)
    obtain ⟨j, rfl⟩ := mem
    rw [strict_coeff] at hh
    exact T.avoid j (Finsupp.mem_support_iff.mpr hh)
  · intro i hi
    obtain ⟨B, miss⟩ := Model.blocks (π ≫ X ↘ Spec (.of l)) multiples T.minimal
      (E - U) exceptional i hi
    exact ⟨B, fun j ↦ strict_zero σ F _ (miss j)⟩

end Surfaces.Red.Model
