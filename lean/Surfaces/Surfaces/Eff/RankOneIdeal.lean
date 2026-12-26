/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ProjectionDepth

/-! # Rank-one reflexive modules as nonzero ideals -/

public section

open Module

namespace Surfaces.Eff

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]

theorem rank_one_injective [IsTorsionFree R M] (rank : finrank R M = 1)
    (f : M →ₗ[R] R) (x : M) (hx : f x ≠ 0) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro y hy
  by_contra ne
  have ind : LinearIndependent R ![x, y] := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    change ∑ j : Fin 2, g j • ![x, y] j = 0 at hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have eq := congrArg f hg
    rw [map_add, map_smul, map_smul, hy, smul_zero, add_zero, map_zero, smul_eq_mul] at eq
    have z := (mul_eq_zero.mp eq).resolve_right hx
    rw [z, zero_smul, zero_add] at hg
    fin_cases i
    · exact z
    exact (smul_eq_zero.mp hg).resolve_right ne
  have le := ind.cardinal_lift_le_rank
  rw [rank_eq_one_iff_finrank_eq_one.mpr rank] at le
  norm_num at le

theorem rank_one_ideal [IsReflexive R M] (rank : finrank R M = 1) :
    ∃ I : Ideal R, I ≠ ⊥ ∧ Nonempty (M ≃ₗ[R] I) := by
  have nt : Nontrivial M := by
    by_contra! h
    have := finrank_eq_zero_of_subsingleton (R := R) (M := M)
    omega
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨f, hf⟩ : ∃ f : M →ₗ[R] R, f x ≠ 0 := by
    by_contra! h
    apply hx
    apply (bijective_dual_eval R M).injective
    ext g
    exact (h g).trans (map_zero g).symm
  refine ⟨LinearMap.range f, ?_, ⟨LinearEquiv.ofInjective f (rank_one_injective rank f x hf)⟩⟩
  exact fun e ↦ hf (show f x ∈ (⊥ : Ideal R) from e ▸ LinearMap.mem_range_self f x)

end Surfaces.Eff
