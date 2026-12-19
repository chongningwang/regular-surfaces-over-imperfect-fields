/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiberMultiple

/-! # The genus of components of a negative fiber

Start with any nonzero subcycle whose adjunction expression is nonnegative.
If a component has positive intersection with the subcycle, add a copy of
that component. The expression cannot decrease. Otherwise proportionality
to the full fiber contradicts the negative canonical degree.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K D F : SchemeWeilDivisor X}

theorem support_le (d : ∀ i, 0 ≤ D i) (le : D ≤ F) : D.support ⊆ F.support := by
  intro i hi
  exact Finsupp.mem_support_iff.mpr
    ((d i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm |>.trans_le (le i)).ne'

theorem Linked.expand (conn : Linked h F) (pos : ∀ i, 0 ≤ F i)
    (flat : ∀ i ∈ F.support, row h i F = 0) (neg : h.pairing F K < 0)
    (d : ∀ i, 0 ≤ D i) (ne : D ≠ 0) (le : D ≤ F) (good : 0 ≤ h.pairing D (K + D)) :
    ∃ i, 0 < row h i D ∧ D + primeDiv i ≤ F := by
  classical
  have sub := support_le d le
  have ex : ∃ i ∈ F.support, 0 < row h i D := by
    by_contra! nonpos
    have z : h.pairing F D = 0 := by
      rw [h.pairing_comm, expand_left]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [flat i (sub hi), mul_zero]
    rw [expand_left] at z
    have orth (i) (hi : i ∈ F.support) : row h i D = 0 := by
      have e := (Finset.sum_eq_zero_iff_of_nonpos
        (fun j hj ↦ mul_nonpos_of_nonneg_of_nonpos (pos j) (nonpos j hj))).mp z i hi
      exact (mul_eq_zero.mp e).resolve_left (Finsupp.mem_support_iff.mp hi)
    have nz : F ≠ 0 := by
      rintro rfl
      simp at neg
    obtain ⟨a, b, ha, eq⟩ := conn.proportional nz pos flat sub orth
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ne
    have e := DFunLike.congr_fun eq i
    simp only [Finsupp.smul_apply, smul_eq_mul] at e
    have p := mul_pos ha ((d i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm)
    rw [e] at p
    have hb := pos_of_mul_pos_left p (pos i)
    have dn := congrArg (fun A ↦ h.pairing A K) eq
    simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul] at dn
    have dd : h.pairing D D = 0 := by
      rw [expand_left]
      exact Finset.sum_eq_zero fun t ht ↦ by rw [orth t (sub ht), mul_zero]
    rw [map_add, dd, add_zero] at good
    exact (mul_neg_of_pos_of_neg hb neg).not_ge (dn ▸ mul_nonneg ha.le good)
  obtain ⟨i, hi, gt⟩ := ex
  have lt : D i < F i := by
    by_contra! ge
    have hz := away_nonneg h (A := F - D)
      (fun j ↦ by rw [Finsupp.sub_apply]; exact sub_nonneg.mpr (le j)) (i := i)
      (by rw [Finsupp.sub_apply]; exact sub_eq_zero.mpr (ge.antisymm (le i)))
    rw [map_sub, flat i hi] at hz
    omega
  refine ⟨i, gt, Finsupp.le_def.mpr fun j ↦ ?_⟩
  by_cases ej : j = i
  · rw [ej, Finsupp.add_apply, primeDiv, Finsupp.single_eq_same]
    omega
  rw [Finsupp.add_apply, primeDiv, Finsupp.single_eq_of_ne ej, add_zero]
  exact le j

theorem adjunction_growth (th : h.SerreTheory K) {i : CodimensionOnePoint X}
    (pos : 0 < row h i D) :
    h.pairing D (K + D) ≤ h.pairing (D + primeDiv i) (K + (D + primeDiv i)) := by
  have low := Int.le_of_dvd pos (row_dvd h i D)
  rw [map_add h.pairing, LinearMap.add_apply]
  change _ ≤ _ + row h i _
  simp only [map_add, h.pairing_comm D (primeDiv i), row_prime]
  change _ ≤ _ + (_ + row h i D) + _
  linarith [th.adjunction i, Int.natCast_nonneg (curveGenus k i)]


theorem Linked.subcycle_negative (conn : Linked h F) (th : h.SerreTheory K)
    (pos : ∀ i, 0 ≤ F i) (flat : ∀ i ∈ F.support, row h i F = 0) (neg : h.pairing F K < 0)
    (d : ∀ i, 0 ≤ D i) (ne : D ≠ 0) (le : D ≤ F) : h.pairing D (K + D) < 0 := by
  obtain ⟨H, -, -, ample⟩ := h.positive_section
  let w (D : SchemeWeilDivisor X) := (h.pairing (F - D) H).toNat
  induction e : w D using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    by_contra! good
    obtain ⟨i, gt, sub⟩ := conn.expand pos flat neg d ne le good
    have less : w (D + primeDiv i) < n := by
      have nn := pair_nonneg h (A := F - (D + primeDiv i)) (B := H)
        (fun j ↦ by rw [Finsupp.sub_apply]; exact sub_nonneg.mpr (sub j))
        (fun j ↦ (ample j).le)
      rw [← e]
      unfold w
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at nn ⊢
      have step : 0 < h.pairing (primeDiv i) H := ample i
      omega
    have strict := ih _ less (D := D + primeDiv i)
      (fun j ↦ by
        rw [Finsupp.add_apply]
        exact add_nonneg (d j) ((show 0 ≤ primeDiv i from Finsupp.single_nonneg.mpr zero_le_one) j))
      (by
        intro z
        have ze := DFunLike.congr_fun z i
        rw [Finsupp.add_apply, primeDiv, Finsupp.single_eq_same, Finsupp.zero_apply] at ze
        have := d i
        omega) sub rfl
    exact strict.not_ge (good.trans (adjunction_growth th gt))

theorem Linked.genus_lt (conn : Linked h F) (th : h.SerreTheory K)
    (pos : ∀ i, 0 ≤ F i) (flat : ∀ i ∈ F.support, row h i F = 0) (neg : h.pairing F K < 0)
    {i} (hi : i ∈ F.support) : (curveGenus k i : ℤ) < weight k i := by
  have gt := (pos i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm
  have le : primeDiv i ≤ F := by
    refine Finsupp.le_def.mpr fun j ↦ ?_
    by_cases eq : j = i
    · rw [eq, primeDiv, Finsupp.single_eq_same]
      omega
    rw [primeDiv, Finsupp.single_eq_of_ne eq]
    exact pos j
  have bad : row h i (K + primeDiv i) < 0 :=
    conn.subcycle_negative th pos flat neg (D := primeDiv i)
      (fun j ↦ (show 0 ≤ primeDiv i from Finsupp.single_nonneg.mpr zero_le_one) j)
      (Finsupp.single_ne_zero.mpr one_ne_zero) le
  rw [map_add, row_prime, th.adjunction] at bad
  omega

end Surfaces.Eff
