/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Local.ChartConstants

/-! # First-order restrictions on the supporting chart -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.LinearSystem

universe u

variable {X : Scheme.{u}}

open RegularSurface Module

/-- A subspace of a two-dimensional vector space has a spanning pair,
allowing zeros when its dimension is smaller. -/
theorem span_two {K M : Type u} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (small : finrank K M ≤ 2) :
    ∃ a b : M, ∀ x : M, ∃ r s : K, r • a + s • b = x := by
  classical
  interval_cases e : finrank K M
  · have := finrank_zero_iff.mp e
    exact ⟨0, 0, fun x ↦ ⟨0, 0, Subsingleton.elim _ _⟩⟩
  · let b := finBasisOfFinrankEq K M e
    refine ⟨b 0, 0, fun x ↦ ⟨b.repr x 0, 0, ?_⟩⟩
    simpa using b.sum_repr x
  · let b := finBasisOfFinrankEq K M e
    refine ⟨b 0, b 1, fun x ↦ ⟨b.repr x 0, b.repr x 1, ?_⟩⟩
    simpa only [Fin.sum_univ_two] using b.sum_repr x

/-- Lift a spanning pair of the image of a semilinear map, using the
surjection on constants for its coefficients. -/
theorem lift_two {R K N M : Type u} [CommRing R] [Field K] [AddCommGroup N] [Module R N]
    [AddCommGroup M] [Module K M] {σ : R →+* K} (sur : Function.Surjective σ)
    (f : N →ₛₗ[σ] M) (dim : finrank K M = 2) :
    ∃ a b : N, ∀ x : N, ∃ r s : R, f (x - (r • a + s • b)) = 0 := by
  have : RingHomSurjective σ := ⟨sur⟩
  have : Fact (finrank K M = 2) := ⟨dim⟩
  have : FiniteDimensional K M := FiniteDimensional.of_fact_finrank_eq_two
  obtain ⟨a, b, span⟩ := span_two ((Submodule.finrank_le f.range).trans dim.le)
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp a.property
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp b.property
  refine ⟨u, v, fun x ↦ ?_⟩
  obtain ⟨r, s, eq⟩ := span ⟨f x, LinearMap.mem_range.mpr ⟨x, rfl⟩⟩
  obtain ⟨c, rfl⟩ := sur r
  obtain ⟨d, rfl⟩ := sur s
  refine ⟨c, d, ?_⟩
  rw [map_sub, map_add, map_smulₛₗ, map_smulₛₗ, hu, hv, sub_eq_zero]
  exact congrArg Subtype.val eq.symm

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] (h : RegularSurface k X)
  {i : CodimensionOnePoint X}

include h in
/-- The space of sections of the conormal line has dimension two over
the exact constants of E. -/
theorem conormal_rank (first : (prime i).IsExceptionalCurveOfFirstKind) :
    finrank Γ((prime i).subscheme, ⊤)
      Γ((Scheme.Modules.pullback (prime i).subschemeι).obj (prime i).sheaf, ⊤) = 2 := by
  let _ := curveOver k i
  have := h.prime_curve i
  let P := (InvertibleSheaf.pullback (prime i).subschemeι).obj
    first.isEffectiveCartier.toInvertibleSheaf
  have eq : P.eulerDegree k = (1 : ℕ) * weight k i := by
    have d := first.intersectionNumber_mk_toInvertibleSheaf k
    rw [intersectionNumber_def, pullback_mk, eulerDegree_mk] at d
    rw [Nat.cast_one, one_mul]
    exact d
  have dim := (h.exceptional_restriction first P 1 eq).2.1
  rw [finrank_cohomology_eq_finrank_cohomology_zero_trivial_mul k
    first.isField_globalSections, Nat.cast_mul, (cohomologyZeroLinearEquiv P.obj).finrank_eq] at dim
  have obj : P.obj = (Scheme.Modules.pullback (prime i).subschemeι).obj (prime i).sheaf := by
    rw [show P = _ from rfl, InvertibleSheaf.pullback_obj_obj,
      first.isEffectiveCartier.toInvertibleSheaf_obj]
  rw [← obj]
  have pos := h.weight_positive i
  have eq' : (finrank Γ((prime i).subscheme, ⊤) Γ(P.obj, ⊤) : ℤ) = 2 := by
    apply mul_left_cancel₀ pos.ne'
    rw [mul_comm _ (2 : ℤ)]
    rw [Nat.cast_one, show (1 : ℤ) + 1 = 2 from rfl] at dim
    exact dim
  exact_mod_cast eq'

end Surfaces.Red.LinearSystem
