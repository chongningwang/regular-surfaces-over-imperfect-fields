/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Contractions.Transport

/-! # The signed exceptional part on a minimal resolution -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Model

open RegularSurface

universe u

variable {k : Type u} [Field k] {A : Model k} {p : ℕ}

theorem off_support (A : Model k) (D : SchemeWeilDivisor A.X) (eff : ∀ i, 0 ≤ D i)
    (t : CodimensionOnePoint A.X) (miss : D t = 0) : 0 ≤ row A.regular t D := by
  have decomp : D = ∑ i ∈ D.support, D i • Finsupp.single i (1 : ℤ) := by
    simp only [Finsupp.smul_single, Int.zsmul_eq_mul, mul_one]
    exact (Finsupp.sum_single D).symm
  rw [row, decomp, map_sum]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  have ne : t ≠ i := fun eq ↦ Finsupp.mem_support_iff.mp hi (eq ▸ miss)
  rw [map_smul, smul_eq_mul, pairing_single, one_mul, one_mul]
  exact mul_nonneg (eff i) (A.regular.entry_facts ne).2

/-- The part on one connected component is a signed sum of exceptional primes.
The remainder is orthogonal to every prime on the component. -/
structure Block (A : Model k) (G : SchemeWeilDivisor A.X) (t : CodimensionOnePoint A.X) where
  ι : Type u
  finite : Fintype ι
  e : ι ↪ CodimensionOnePoint A.X
  member : ∃ i, e i = t
  cycle : letI := finite; Exceptional.Cycle (fun i j ↦ A.regular.entry (e i) (e j))
  negative : ∀ i, A.regular.entry (e i) (e i) < 0
  minimal : ∀ i, ¬ (curveGenus k (e i) = 0 ∧ A.regular.entry (e i) (e i) = -weight k (e i))
  rest : SchemeWeilDivisor A.X
  orthogonal : ∀ i, row A.regular (e i) rest = 0
  decomp : letI := finite; G = (∑ i, Finsupp.single (e i) (G (e i))) + rest

theorem Block.sign {G : SchemeWeilDivisor A.X} {t : CodimensionOnePoint A.X}
    (B : A.Block G t) (low : ∀ i, row A.regular (B.e i) G ≤ 0) : 0 ≤ G t := by
  let _ := B.finite
  obtain ⟨j, hj⟩ := B.member
  rw [← hj]
  suffices 0 ≤ (G (B.e j) : ℚ) by exact_mod_cast this
  apply B.cycle.nonnegative (fun i ↦ G (B.e i))
  intro i
  have l := low i
  have hh := congrArg (row A.regular (B.e i)) B.decomp
  rw [map_add, B.orthogonal, add_zero, map_sum] at hh
  rw [hh] at l
  simp only [row, pairing_single, one_mul, mul_comm (G _)] at l
  exact_mod_cast l

/-- Data on the resolution before the signs of the exceptional coefficients
have been determined. M and F are strict transforms. -/
structure Transform (A : Model k) (p : ℕ) where
  M : SchemeWeilDivisor A.X
  F : SchemeWeilDivisor A.X
  G : SchemeWeilDivisor A.X
  mov : ∀ i, 0 ≤ M i
  ne : M ≠ 0
  avoid : ∀ i, ∃ D : SchemeWeilDivisor A.X, (∀ j, 0 ≤ D j) ∧ D i = 0 ∧
    A.regular.pairing D = A.regular.pairing M
  fixed : ∀ i, 0 ≤ F i
  blocks : ∀ i ∈ G.support, ∃ B : A.Block G i, ∀ j, F (B.e j) = 0
  formula : A.regular.pairing (-A.K) = A.regular.pairing ((p - 1) • (M + F) + G)

namespace Transform

variable (T : A.Transform p)

theorem nef (i) : 0 ≤ row A.regular i T.M := by
  obtain ⟨D, eff, miss, eq⟩ := T.avoid i
  rw [row, pairing_comm, ← eq, pairing_comm]
  exact A.off_support D eff _ miss

theorem effective (i) : 0 ≤ T.G i := by
  by_cases z : T.G i = 0
  · exact z.ge
  obtain ⟨B, miss⟩ := T.blocks i (Finsupp.mem_support_iff.mpr z)
  apply B.sign
  intro j
  have mk := minimal_degree A.serre _ (B.negative j) (B.minimal j)
  have nn := add_nonneg (T.nef (B.e j)) (A.off_support T.F T.fixed _ (miss j))
  have pos := mul_nonneg (Int.natCast_nonneg (p - 1)) nn
  have eq := DFunLike.congr_fun T.formula (Finsupp.single (B.e j) 1)
  rw [pairing_comm, pairing_comm _ (_ + _), map_neg, map_add, map_nsmul,
    nsmul_eq_mul, map_add] at eq
  unfold row at mk pos ⊢
  omega

include T in
theorem correction : A.Correction p := by
  refine ⟨T.M, (p - 1) • T.F + T.G, T.mov, T.ne, T.nef, fun i ↦ ?_, ?_⟩
  · rw [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (T.fixed i)) (T.effective i)
  rw [T.formula, smul_add, add_assoc]

end Transform
end Surfaces.Red.Model
