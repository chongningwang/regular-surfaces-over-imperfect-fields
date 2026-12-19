/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Resolution

/-! # A direct sum over the reducible fiber in Proposition 4.12

For every component T, adjunction and negative self-intersection imply
-K.T ≤ [H⁰(T,O) : k]. If -K.T is positive the cleared pullback H of the general
fiber has positive intersection with T, hence H.T ≥ [H⁰(T,O) : k]. Summing gives
2r ≤ c₁r with c₁ the numerator. This avoids counting exceptional curves.
-/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u v

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  {ι : Type v} [Fintype ι] [DecidableEq ι] {p : ℕ} {h : RegularSurface k Y}

open RegularSurface

namespace NumericalResolution

variable (R : NumericalResolution h p ι)

/-- Intersections of the components over a closed point of degree r. The weight is
the degree of the constant field of T. The adjunction inequality discards h¹(T,O). -/
structure Reducible where
  r : ℤ
  pos : 0 < r
  T : Finset (CodimensionOnePoint Y)
  mult : CodimensionOnePoint Y → ℕ
  positive : ∀ t ∈ T, 0 < mult t
  neighbor : ∀ t ∈ T, ∃ s ∈ T, s ≠ t ∧
    ((prime t).subschemeι ⁻¹' (prime s).support).Nonempty
  vertical : ∀ t ∈ T, ∑ s ∈ T, (mult s : ℤ) * h.entry t s = 0
  disjoint : ∀ t ∈ T, row h t R.F = 0
  minimal : ∀ i, 0 ≤ row h (R.e i) R.K
  canonical : ∑ t ∈ T, (mult t : ℤ) * row h t R.K = -2 * r
  horizontal : ∀ i, ∑ t ∈ T, (mult t : ℤ) * h.entry t (R.e i) =
    if i = R.o then r else 0

abbrev H := p • R.F + exceptional R.e R.c

theorem row_sum (t : CodimensionOnePoint Y) (a : ι → ℕ) :
    row h t (exceptional R.e a) = ∑ i, (a i : ℤ) * h.entry t (R.e i) := by
  simp [row, exceptional, h.pairing_single]

variable {R} (B : R.Reducible)

theorem Reducible.total :
    ∑ t ∈ B.T, (B.mult t : ℤ) * row h t R.H = R.c R.o * B.r := by
  calc
    _ = ∑ t ∈ B.T, ∑ i, (R.c i : ℤ) * ((B.mult t : ℤ) * h.entry t (R.e i)) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [H, map_add, map_nsmul, B.disjoint t ht, smul_zero, zero_add, R.row_sum,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, B.horizontal]
      simp

theorem Reducible.negative (t : CodimensionOnePoint Y) (ht : t ∈ B.T) :
    h.entry t t < 0 := by
  obtain ⟨s, hs, ne, meet⟩ := B.neighbor t ht
  by_contra! hn
  have pos : 0 < ∑ j ∈ B.T, (B.mult j : ℤ) * h.entry t j := by
    apply Finset.sum_pos'
    · intro j _
      apply mul_nonneg (Int.natCast_nonneg _)
      by_cases he : t = j
      · exact he ▸ hn
      exact (h.entry_facts he).2
    exact ⟨s, hs, mul_pos (by exact_mod_cast B.positive s hs)
      ((h.entry_incidence ne.symm).2.2.mpr meet)⟩
  exact pos.ne (B.vertical t ht).symm

theorem Reducible.bound (t : CodimensionOnePoint Y) (ht : t ∈ B.T) :
    -row h t R.K ≤ weight k t := by
  have dv := row_dvd h t (Finsupp.single t 1)
  rw [row, h.pairing_single, one_mul, one_mul] at dv
  have := Int.le_of_dvd (neg_pos.mpr (B.negative t ht)) (dvd_neg.mpr dv)
  have := R.serre.adjunction t
  omega

/-- Orthogonality handles contracted components. All other components see only
nonnegative intersections with the exceptional curves. -/
theorem Reducible.compare (hp : 7 ≤ p)
    (formula : ∀ t, row h t (R.K + (p - 1) • R.F + exceptional R.e R.m) = 0)
    (t : CodimensionOnePoint Y) (ht : t ∈ B.T) :
    -row h t R.K ≤ row h t R.H := by
  by_cases ex : ∃ i, R.e i = t
  · obtain ⟨i, rfl⟩ := ex
    rw [H, R.orthogonalF]
    exact neg_nonpos.mpr (B.minimal i)
  have nonneg (i : ι) : 0 ≤ h.entry t (R.e i) :=
    (h.entry_facts fun e ↦ ex ⟨i, e.symm⟩).2
  have nz (i : ι) : 0 < R.c i := (R.data (by omega)).positive (by omega) i
  have term (i : ι) : 0 ≤ (R.c i : ℤ) * h.entry t (R.e i) :=
    mul_nonneg (Int.natCast_nonneg _) (nonneg i)
  have expansion : row h t R.H = ∑ i, (R.c i : ℤ) * h.entry t (R.e i) := by
    rw [H, map_add, map_nsmul, B.disjoint t ht, smul_zero, zero_add, R.row_sum]
  by_cases hk : 0 ≤ row h t R.K
  · rw [expansion]
    exact (neg_nonpos.mpr hk).trans (Finset.sum_nonneg fun i _ ↦ term i)
  have eq := formula t
  rw [map_add, map_add, map_nsmul, B.disjoint t ht, smul_zero, add_zero, R.row_sum] at eq
  have pos : 0 < ∑ i, (R.m i : ℤ) * h.entry t (R.e i) := by omega
  obtain ⟨i, hi, hi'⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (Int.natCast_nonneg _) (nonneg i))).mp pos
  have meet := pos_of_mul_pos_right hi' (Int.natCast_nonneg _)
  have posH : 0 < row h t R.H := by
    rw [expansion]
    exact lt_of_lt_of_le (mul_pos (show (0 : ℤ) < R.c i by exact_mod_cast nz i) meet)
      (Finset.single_le_sum (fun j _ ↦ term j) hi)
  exact (B.bound t ht).trans (Int.le_of_dvd posH (row_dvd h t _))

include B in
theorem Reducible.two_le (hp : 7 ≤ p)
    (formula : ∀ t, row h t (R.K + (p - 1) • R.F + exceptional R.e R.m) = 0) :
    2 ≤ R.c R.o := by
  have le := Finset.sum_le_sum fun t ht ↦
    mul_le_mul_of_nonneg_left (B.compare hp formula t ht) (Int.natCast_nonneg (B.mult t))
  simp only [mul_neg, Finset.sum_neg_distrib, B.canonical, B.total] at le
  have := B.pos
  by_contra! lt
  have := mul_lt_mul_of_pos_right (show (R.c R.o : ℤ) < 2 by omega) this
  linarith

end NumericalResolution

namespace Resolution

variable {Z : Scheme.{u}} {σ : Y ⟶ Z} {multiple : SchemeWeilDivisor Z → LineBundleClass Z}
  (R : Resolution h p ι σ multiple)

/-- The global formulation uses the same numerical fiber. -/
abbrev Reducible := R.numerical.Reducible

abbrev H := p • R.F + exceptional R.e R.c

theorem row_sum (t : CodimensionOnePoint Y) (a : ι → ℕ) :
    row h t (exceptional R.e a) = ∑ i, (a i : ℤ) * h.entry t (R.e i) := by
  simp [row, exceptional, h.pairing_single]

variable {R} (B : R.Reducible)

theorem Reducible.total :
    ∑ t ∈ B.T, (B.mult t : ℤ) * row h t R.H = R.c R.o * B.r :=
  NumericalResolution.Reducible.total B

theorem Reducible.negative (t : CodimensionOnePoint Y) (ht : t ∈ B.T) :
    h.entry t t < 0 :=
  NumericalResolution.Reducible.negative B t ht

theorem Reducible.bound (t : CodimensionOnePoint Y) (ht : t ∈ B.T) :
    -row h t R.K ≤ weight k t :=
  NumericalResolution.Reducible.bound B t ht

theorem Reducible.compare (hp : 7 ≤ p)
    (formula : ∀ t, row h t (R.K + (p - 1) • R.F + exceptional R.e R.m) = 0)
    (t : CodimensionOnePoint Y) (ht : t ∈ B.T) :
    -row h t R.K ≤ row h t R.H :=
  NumericalResolution.Reducible.compare B hp formula t ht

include B in
theorem Reducible.two_le (hp : 7 ≤ p)
    (formula : ∀ t, row h t (R.K + (p - 1) • R.F + exceptional R.e R.m) = 0) :
    2 ≤ R.c R.o :=
  NumericalResolution.Reducible.two_le B hp formula

end Resolution
end Surfaces.Red
