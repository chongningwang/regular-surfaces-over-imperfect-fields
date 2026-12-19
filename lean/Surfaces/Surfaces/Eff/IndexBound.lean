/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.EndpointTest

/-! # An integral index bound on the positive endpoint

Write −K ≡ nH + E with E effective and H nef and big. If eH has a
numerically equivalent effective representative, adjunction and
divisibility over the constant field of a component give n ≤ e + 2.
We keep the equality case for the characteristic-three argument.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A : Model k} {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {n e : ℕ}

/-- An effective integral representative of a numerical multiple. -/
structure EffectiveMultiple (h : RegularSurface k X) (H D : SchemeWeilDivisor X)
    (e : ℕ) : Prop where
  pos : 0 < e
  eff : ∀ i, 0 ≤ D i
  multiple : h.pairing D = e • h.pairing H

/-- Numerical comparison with a nef integral class of positive square. -/
structure IndexRelation (A : Model k) (H E : SchemeWeilDivisor A.X) (n : ℕ) : Prop where
  nef : ∀ i, 0 ≤ row A.regular i H
  big : 0 < A.regular.pairing H H
  eff : ∀ i, 0 ≤ E i
  canonical : A.regular.pairing (-A.K) = n • A.regular.pairing H + A.regular.pairing E

theorem EffectiveMultiple.degree {H D : SchemeWeilDivisor X} (m : EffectiveMultiple h H D e)
    (i : CodimensionOnePoint X) : row h i D = e * row h i H := by
  rw [row, h.pairing_comm, m.multiple, LinearMap.smul_apply, nsmul_eq_mul, h.pairing_comm]

theorem EffectiveMultiple.nonzero {H D : SchemeWeilDivisor X} (m : EffectiveMultiple h H D e)
    (big : 0 < h.pairing H H) : D ≠ 0 := by
  have ht : 0 < h.pairing D H := by
    rw [m.multiple, LinearMap.smul_apply, nsmul_eq_mul]
    exact mul_pos (Int.natCast_pos.mpr m.pos) big
  intro z
  rw [z, map_zero, LinearMap.zero_apply] at ht
  exact lt_irrefl _ ht

theorem PositiveEnd.entry_pos (pt : PositiveEnd A) (i j : CodimensionOnePoint A.X) :
    0 < A.regular.entry i j := by
  by_cases eq : i = j
  · exact eq ▸ pt.2.1 i
  have r := pt.rank (primeDiv i) (primeDiv j) (primeDiv j)
  simp only [primeDiv, A.regular.pairing_single, one_mul] at r
  exact lt_of_le_of_ne (A.regular.entry_facts eq).2 (fun z ↦ by
    rw [← z, zero_mul] at r
    exact (mul_pos (pt.2.1 i) (pt.2.1 j)).ne' r)

theorem PositiveEnd.effective_pos (pt : PositiveEnd A) {D : SchemeWeilDivisor A.X}
    (eff : ∀ i, 0 ≤ D i) (ne : D ≠ 0) (i) : 0 < row A.regular i D := by
  rw [row_eq_sum]
  exact Finset.sum_pos (fun j hj ↦ mul_pos ((eff j).lt_of_ne
    (Finsupp.mem_support_iff.mp hj).symm) (pt.entry_pos j i))
    (Finsupp.support_nonempty_iff.mpr ne)

namespace IndexRelation

variable {H D E : SchemeWeilDivisor A.X} (rel : IndexRelation A H E n)
  (pt : PositiveEnd A) (m : EffectiveMultiple A.regular H D e)

include rel

theorem equation (i : CodimensionOnePoint A.X) :
    -row A.regular i A.K = n * row A.regular i H + row A.regular i E := by
  have h := DFunLike.congr_fun rel.canonical (primeDiv i)
  rw [map_neg, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
    nsmul_eq_mul, A.regular.pairing_comm, A.regular.pairing_comm H, A.regular.pairing_comm E] at h
  exact h

include pt

theorem positive (i : CodimensionOnePoint A.X) : 0 < row A.regular i H := by
  have eq := pt.rank (primeDiv i) H H
  change _ * _ = row A.regular i H * row A.regular i H at eq
  have pos : 0 < A.regular.pairing (primeDiv i) (primeDiv i) :=
    (row_prime A.regular i i).symm ▸ pt.2.1 i
  exact (rel.nef i).lt_of_ne fun z ↦ by
    rw [← z, zero_mul] at eq
    exact (mul_pos pos rel.big).ne' eq

include m

theorem inequalities {i : CodimensionOnePoint A.X} (hi : i ∈ D.support) :
    (n : ℤ) * row A.regular i H + row A.regular i E ≤
      2 * weight k i + A.regular.entry i i ∧
    weight k i ≤ row A.regular i H ∧
    A.regular.entry i i ≤ (e : ℤ) * row A.regular i H ∧ 0 ≤ row A.regular i E := by
  have adj := A.serre.adjunction i
  have r := row_lower A.regular m.eff i
  have d := (m.eff i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm
  rw [m.degree] at r
  rw [← rel.equation]
  refine ⟨by omega, Int.le_of_dvd (rel.positive pt i) (row_dvd A.regular i H),
    (le_mul_of_one_le_left (pt.2.1 i).le (show 1 ≤ D i from d)).trans r, ?_⟩
  by_cases z : E = 0
  · rw [z, map_zero]
  exact (pt.effective_pos rel.eff z i).le

theorem bound : n ≤ e + 2 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (m.nonzero rel.big)
  obtain ⟨a, b, c, d⟩ := rel.inequalities pt m hi
  have le : (n : ℤ) * row A.regular i H ≤ ((e : ℤ) + 2) * row A.regular i H := by
    rw [add_mul]
    omega
  exact_mod_cast le_of_mul_le_mul_right le (rel.positive pt i)

theorem equality (top : n = e + 2) :
    E = 0 ∧ ∃ i : CodimensionOnePoint A.X, D = primeDiv i ∧
      (e : ℤ) * A.regular.pairing H H = weight k i := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (m.nonzero rel.big)
  obtain ⟨a, b, c, d⟩ := rel.inequalities pt m hi
  rw [top, Nat.cast_add, Nat.cast_ofNat, add_mul] at a
  have zero : E = 0 := by
    by_contra ne
    have := pt.effective_pos rel.eff ne i
    omega
  have g : row A.regular i H = weight k i := by omega
  have eq : D = primeDiv i := by
    by_contra ne
    have eff (j) : 0 ≤ (D - primeDiv i) j := by
      by_cases ji : j = i
      · subst j
        have := (m.eff i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm
        simp only [primeDiv, Finsupp.sub_apply, Finsupp.single_eq_same]
        omega
      simpa [primeDiv, Finsupp.single_eq_of_ne ji] using m.eff j
    have z := pt.effective_pos eff (sub_ne_zero.mpr ne) i
    rw [map_sub, row_prime, m.degree] at z
    omega
  have mul := DFunLike.congr_fun m.multiple H
  rw [eq, LinearMap.smul_apply, nsmul_eq_mul] at mul
  exact ⟨zero, i, eq, mul.symm.trans g⟩

end IndexRelation

end Surfaces.Eff
