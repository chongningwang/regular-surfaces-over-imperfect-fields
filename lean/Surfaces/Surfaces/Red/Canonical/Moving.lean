/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Divisor

/-! # Removing the fixed divisor from the complete Weil linear system -/

public section
noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open WeilDivisor SchemeWeilDivisor

namespace Surfaces.Red.Canonical

universe u

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]

/-- No prime is contained in every member of the complete linear system. -/
@[expose] def Movable (M : SchemeWeilDivisor Y) : Prop :=
  0 ≤ M ∧ ∀ t, ∃ A ∈ (orders Y).completeLinearSystem M, A t = 0

/-- The largest common effective subdivisor. -/
@[expose] def Fixed (C F : SchemeWeilDivisor Y) : Prop :=
  0 ≤ F ∧ IsGreatest {D | ∀ A ∈ (orders Y).completeLinearSystem C, D ≤ A} F

theorem split {C : SchemeWeilDivisor Y} (pos : 0 ≤ C) :
    ∃ M F : SchemeWeilDivisor Y, C = M + F ∧ Movable M ∧ Fixed C F := by
  classical
  let S := (orders Y).completeLinearSystem C
  have hc : C ∈ S := (orders Y).self_mem_completeLinearSystem pos
  have least (t : CodimensionOnePoint Y) : ∃ n : ℤ, (∃ A ∈ S, A t = n) ∧
      ∀ m : ℤ, (∃ A ∈ S, A t = m) → n ≤ m := by
    refine Int.exists_least_of_bdd ⟨0, ?_⟩ ⟨C t, C, hc, rfl⟩
    rintro _ ⟨A, ha, rfl⟩
    exact coeff_nonneg (((orders Y).mem_completeLinearSystem.mp ha).1) t
  choose f rep low using least
  have nn (t) : 0 ≤ f t := by
    obtain ⟨A, ha, e⟩ := rep t
    rw [← e]
    exact coeff_nonneg (((orders Y).mem_completeLinearSystem.mp ha).1) t
  have fin : (Function.support f).Finite := by
    refine C.support.finite_toSet.subset fun t ht ↦ Finsupp.mem_support_iff.mpr ?_
    exact (lt_of_lt_of_le (lt_of_le_of_ne (nn t) (Ne.symm ht)) (low t _ ⟨C, hc, rfl⟩)).ne'
  let F : SchemeWeilDivisor Y := Finsupp.ofSupportFinite f fin
  have le (A) (ha : A ∈ S) : F ≤ A := Finsupp.le_def.mpr fun t ↦ low t _ ⟨A, ha, rfl⟩
  refine ⟨C - F, F, (sub_add_cancel _ _).symm, ⟨sub_nonneg.mpr (le C hc), ?_⟩,
    (nonneg_iff _).mpr nn, le, ?_⟩
  · intro t
    obtain ⟨A, ha, e⟩ := rep t
    refine ⟨A - F, (orders Y).mem_completeLinearSystem.mpr
      ⟨sub_nonneg.mpr (le A ha), ?_⟩, sub_eq_zero.mpr e⟩
    obtain ⟨g, hg⟩ := ((orders Y).linearlyEquivalent_iff_exists_principalDivisor).mp
      ((orders Y).mem_completeLinearSystem.mp ha).2
    exact (orders Y).linearlyEquivalent_iff_exists_principalDivisor.mpr
      ⟨g, by rw [hg]; abel⟩
  · intro B hb
    apply Finsupp.le_def.mpr
    intro t
    obtain ⟨A, ha, e⟩ := rep t
    change B t ≤ f t
    rw [← e]
    exact Finsupp.le_def.mp (hb A ha) t

/-- A second regular tuple whose determinant ratio has a pole forces movement. -/
theorem moves {E : Type*} [Field E] [Algebra E Y.functionField]
    {p : ℕ} [ExpChar Y.functionField p] (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E Y.functionField))
    {ι : Type*} [Fintype ι] (bases : LocalBases E Y ι)
    {C : SchemeWeilDivisor Y} {x : ι → Y.functionField}
    (loc : ∀ t : CodimensionOnePoint Y, ∀ b : ι → Y.functionField,
      Generates E (localRing t) b → Algebra.adjoin E (Set.range b) = ⊤ →
      ∃ d ∈ localRing t, d ≠ 0 ∧ top E p x = (d ^ (p - 1)) • top E p b ∧
        C t = Y.ord d (t : Y))
    (nz : top E p x ≠ 0) {y : ι → Y.functionField}
    (reg : ∀ t, ∀ i, y i ∈ localRing (Y := Y) t)
    {a : Y.functionField} (change : top E p y = (a ^ (p - 1)) • top E p x)
    (pole : ∃ t : CodimensionOnePoint Y, Y.ord a (t : Y) < 0)
    {F : SchemeWeilDivisor Y} (fixed : Fixed C F) : C ≠ F := by
  obtain ⟨t, neg⟩ := pole
  have na : a ≠ 0 := by rintro rfl; simp at neg
  let u := Additive.ofMul (Units.mk0 a na)
  let P := (orders Y).principalDivisor u
  have val (i : CodimensionOnePoint Y) : P i = Y.ord a (i : Y) := by
    change coeff P i = _
    rw [show P = _ from rfl, OrderSystem.coeff_principalDivisor, OrderSystem.ofScheme_ord,
      orderAt_apply]
    rfl
  have mem : C + P ∈ (orders Y).completeLinearSystem C := by
    refine (orders Y).mem_completeLinearSystem_iff_exists_principalDivisor.mpr
      ⟨(nonneg_iff _).mpr ?_, u, rfl⟩
    intro i
    obtain ⟨b, gen, rat⟩ := bases i
    obtain ⟨d, _, nd, eq, v⟩ := loc i b gen rat
    obtain ⟨r, hr, er⟩ := comparison ht gen rat y (reg i)
    have nb : top E p b ≠ 0 := fun h ↦ nz (by rw [eq, h, smul_zero])
    rw [change, eq, smul_smul, ← mul_pow] at er
    have same := smul_left_injective _ nb er
    have nn := regular_order i ((localRing i).pow_mem hr (p - 1))
    rw [← same, Scheme.ord_pow, Scheme.ord_mul na nd] at nn
    change 0 ≤ C i + P i
    rw [v, val, add_comm]
    exact nonneg_of_mul_nonneg_right nn (by omega : (0 : ℤ) < ↑(p - 1))
  intro e
  have h := Finsupp.le_def.mp (fixed.2.1 _ mem) t
  rw [← e, Finsupp.add_apply, val] at h
  omega

end Surfaces.Red.Canonical
