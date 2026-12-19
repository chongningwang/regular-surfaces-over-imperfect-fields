/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Big
public import Surfaces.Red.Intersection.Numerical
public import Surfaces.Red.Intersection.PositiveCone
public import Surfaces.Red.Duality.Symmetry

/-! # Numerical tests and positivity of effective divisors
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {A B : SchemeWeilDivisor X}

theorem expand_left (A B : SchemeWeilDivisor X) :
    h.pairing A B = ∑ i ∈ A.support, A i * row h i B := by
  have decomp : A = ∑ i ∈ A.support, A i • Finsupp.single i (1 : ℤ) := by
    simp only [Finsupp.smul_single, Int.zsmul_eq_mul, mul_one]
    exact (Finsupp.sum_single A).symm
  conv_lhs => rw [decomp, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem row_eq_sum (i : CodimensionOnePoint X) (A : SchemeWeilDivisor X) :
    row h i A = ∑ j ∈ A.support, A j * h.entry j i := by
  rw [row, h.pairing_comm, expand_left]
  simp only [row, h.pairing_single, one_mul]

theorem pair_pos (eff : ∀ i, 0 ≤ A i) (ne : A ≠ 0) (pos : ∀ i, 0 < row h i B) :
    0 < h.pairing A B := by
  rw [expand_left]
  refine Finset.sum_pos (fun i hi ↦ ?_) (Finsupp.support_nonempty_iff.mpr ne)
  exact mul_pos (lt_of_le_of_ne (eff i) (Finsupp.mem_support_iff.mp hi).symm) (pos i)

theorem pair_nonneg (eff : ∀ i, 0 ≤ A i) (pos : ∀ i, 0 ≤ row h i B) :
    0 ≤ h.pairing A B := by
  rw [expand_left]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (eff i) (pos i)

theorem away_nonneg (eff : ∀ i, 0 ≤ A i) {i : CodimensionOnePoint X} (out : A i = 0) :
    0 ≤ row h i A := by
  rw [row_eq_sum]
  refine Finset.sum_nonneg fun j hj ↦ mul_nonneg (eff j) (h.entry_facts ?_).2
  rintro rfl
  exact Finsupp.mem_support_iff.mp hj out

theorem numTrivial_rows : NumTrivial k X (h.line A) ↔ ∀ i, row h i A = 0 := by
  constructor
  · intro n i
    let _ := curveOver k i
    have := h.prime_curve i
    rw [row, h.pairing_eq_degree]
    exact n _ (prime i).subschemeι rfl (h.curveDim i)
  · intro n
    obtain ⟨M, rep⟩ := mk_surjective (h.line A)
    rw [← rep, numTrivial_mk]
    apply h.test_of_pairing_zero A M rep.symm
    apply LinearMap.ext
    intro B
    rw [h.pairing_comm, expand_left]
    simp [n]

theorem numTrivial_pair (n : NumTrivial k X (h.line A)) (B : SchemeWeilDivisor X) :
    h.pairing A B = 0 := by
  rw [h.pairing_comm, expand_left]
  simp [(numTrivial_rows h).mp n]

theorem effective_zero (eff : ∀ i, 0 ≤ A i) (n : NumTrivial k X (h.line A)) : A = 0 := by
  obtain ⟨H, -, -, pos⟩ := h.positive_section
  by_contra ne
  exact (pair_pos h eff ne pos).ne' (numTrivial_pair h n H)

theorem line_sub (A B : SchemeWeilDivisor X) :
    h.line (A - B) = h.line A / h.line B := by
  rw [eq_div_iff_mul_eq', ← h.line_add, sub_add_cancel]

theorem ample_rows (amp : (h.line A).IsAmple) (i : CodimensionOnePoint X) :
    0 < row h i A := by
  have := h.proper
  let _ := curveOver k i
  have := h.prime_curve i
  have : RelativeDimensionLE 1 ((prime i).subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (h.curveDim i).le
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
    k (X := (prime i).subscheme) (h.curveDim i).le
  rw [row, h.pairing_eq_degree]
  exact Ample.positive _ k amp

theorem ample_divisor : ∃ H, (h.line H).IsAmple ∧ ∀ i, 0 < row h i H := by
  obtain ⟨L, hl⟩ := h.ample
  obtain ⟨H, rfl⟩ := h.line_surjective L
  exact ⟨H, hl, ample_rows h hl⟩

end Surfaces.Eff
