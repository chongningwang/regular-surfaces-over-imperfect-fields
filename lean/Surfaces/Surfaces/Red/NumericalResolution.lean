/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Symmetry
public import Surfaces.Red.KTrivial
public import Surfaces.Red.Intersection.Birational

/-! # Exceptional intersections and the numerical graph of §4 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace Surfaces.Red

universe u v

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  {ι : Type v} [Fintype ι]

open RegularSurface

/-- The integral exceptional part of a divisor after clearing denominators. -/
@[expose] def exceptional (e : ι ↪ CodimensionOnePoint Y) (a : ι → ℕ) :
    SchemeWeilDivisor Y := ∑ i, Finsupp.single (e i) (a i : ℤ)

theorem exceptional_pair (h : RegularSurface k Y) (e : ι ↪ CodimensionOnePoint Y)
    (a : ι → ℕ) (D : SchemeWeilDivisor Y) :
    h.pairing (exceptional e a) D = ∑ i, (a i : ℤ) * row h (e i) D := by
  simp only [exceptional, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_one (a i : ℤ), ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  simp [row]

/-- Intersections on the exceptional locus over a single point, before identifying
a section. The three cleared divisors are tested only against these primes. -/
structure ExceptionalData (h : RegularSurface k Y) (p : ℕ) (ι : Type v) [Fintype ι]
    [DecidableEq ι] where
  e : ι ↪ CodimensionOnePoint Y
  o : ι
  F : SchemeWeilDivisor Y
  V : SchemeWeilDivisor Y
  K : SchemeWeilDivisor Y
  b : ℕ
  a : ι → ℕ
  c : ι → ℕ
  d : ι → ℕ
  m : ι → ℕ
  v : ι → ℕ
  negative : ∀ i, h.entry (e i) (e i) < 0
  connected : ∀ j, Relation.ReflTransGen (fun i l ↦ i ≠ l ∧
    ((prime (e i)).subschemeι ⁻¹' (prime (e l)).support).Nonempty) o j
  positive : 0 < m o
  coefficients : ∀ i, m i * p = a i + (p - 1) * (c i + d i)
  residual : ∀ i, row h (e i) V = v i
  orthogonalF : ∀ i, row h (e i) (p • F + exceptional e c) = 0
  orthogonalV : ∀ i, row h (e i) (p • V + exceptional e d) = 0
  orthogonalK : ∀ i, row h (e i) (p • K + exceptional e a) = 0
  characteristic : ExpChar k p
  canonicalBundle : ∃ ω : InvertibleSheaf Y,
    IsCanonical k Y ω ∧ h.line K = LineBundleClass.mk ω

namespace ExceptionalData

variable [DecidableEq ι] {h : RegularSurface k Y} {p : ℕ} (R : ExceptionalData h p ι)

theorem serre : h.SerreTheory R.K := by
  obtain ⟨ω, can, rep⟩ := R.canonicalBundle
  exact h.serreTheory can rep

/-- Clear denominators in the pullback of the canonical relation. -/
theorem clear :
    p • (R.K + (p - 1) • (R.F + R.V) + exceptional R.e R.m) =
      p • R.K + exceptional R.e R.a + (p - 1) •
        (p • R.F + exceptional R.e R.c + (p • R.V + exceptional R.e R.d)) := by
  have coeff : p • exceptional R.e R.m = exceptional R.e R.a +
      (p - 1) • (exceptional R.e R.c + exceptional R.e R.d) := by
    simp only [exceptional, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finsupp.smul_single, ← Finsupp.single_add, nsmul_eq_mul]
    congr 1
    exact_mod_cast (Nat.mul_comm _ _).trans (R.coefficients i)
  rw [smul_add, coeff, smul_add, smul_comm p (p - 1)]
  simp only [smul_add]
  abel

/-- Every exceptional curve is orthogonal to the full canonical relation. -/
theorem formula_at (i : ι) :
    row h (R.e i) (R.K + (p - 1) • (R.F + R.V) + exceptional R.e R.m) = 0 := by
  have := R.characteristic
  have nz : (p : ℤ) ≠ 0 := by exact_mod_cast (expChar_pos k p).ne'
  apply mul_left_cancel₀ nz
  rw [← nsmul_eq_mul, ← map_nsmul, R.clear, map_add, R.orthogonalK,
    map_nsmul, map_add, R.orthogonalF, R.orthogonalV, add_zero, smul_zero, add_zero, mul_zero]

theorem formula :
    row h (R.e R.o) (R.K + (p - 1) • (R.F + R.V) + exceptional R.e R.m) = 0 :=
  R.formula_at R.o

@[expose] def n (i : ι) := (-h.entry (R.e i) (R.e i)).toNat

@[expose] def edge (i j : ι) := (h.entry (R.e i) (R.e j)).toNat

theorem square (i : ι) : h.entry (R.e i) (R.e i) = -(R.n i : ℤ) := by
  have := R.negative i
  unfold n
  omega

theorem incidence (i j : ι) (hne : i ≠ j) :
    0 < R.edge i j ↔ ((prime (R.e i)).subschemeι ⁻¹' (prime (R.e j)).support).Nonempty :=
  by
    rw [← (h.entry_incidence (R.e.injective.ne hne)).2.2, edge]
    omega

theorem expand (a : ι → ℕ) (j : ι) :
    row h (R.e j) (exceptional R.e a) =
      (∑ i, a i * R.edge i j : ℕ) - (a j : ℤ) * R.n j := by
  unfold row
  rw [h.pairing_comm, exceptional_pair]
  push_cast
  have term : (a j : ℤ) * R.n j =
      ∑ i, if i = j then (a i : ℤ) * R.n i else 0 := by simp
  rw [term, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [row, h.pairing_single, one_mul, one_mul]
  by_cases he : i = j
  · subst i
    simp [edge, R.square j]
  · have hn := (h.entry_facts (R.e.injective.ne he)).2
    simp [he, edge, Int.toNat_of_nonneg hn]

end ExceptionalData

/-- Exceptional data after identifying the section and its constant field. -/
structure NumericalResolution (h : RegularSurface k Y) (p : ℕ) (ι : Type v) [Fintype ι]
    [DecidableEq ι] extends ExceptionalData h p ι where
  odd : b % 2 = 1
  moving : ℕ
  rest : ℕ
  generic : (p - 1) * moving + (m o + rest) = 2
  sectionF : ∀ i, row h (e i) F = if i = o then (b : ℤ) else 0
  constants : weight k (e o) = 1

namespace NumericalResolution

variable [DecidableEq ι] {h : RegularSurface k Y} {p : ℕ} (R : NumericalResolution h p ι)

theorem canonical : row h (R.e R.o) (p • R.K + exceptional R.e R.a) = 0 :=
  R.orthogonalK R.o

abbrev genus := curveGenus k (R.e R.o)

theorem adj : row h (R.e R.o) R.K + h.entry (R.e R.o) (R.e R.o) =
    2 * (R.genus : ℤ) - 2 := by
  rw [R.serre.adjunction, R.constants, mul_one]

theorem cutEq (j : ι) :
    R.c j * R.n j = p * (if j = R.o then R.b else 0) + ∑ i, R.c i * R.edge i j := by
  have eq := R.orthogonalF j
  rw [map_add, map_nsmul, R.sectionF, R.expand, nsmul_eq_mul] at eq
  zify
  push_cast at eq ⊢
  split_ifs at * <;> omega

/-- Compute the same mixed intersection in both orders. -/
theorem mixed (hp : 0 < p) : R.b * R.d R.o = ∑ i, R.c i * R.v i := by
  have zeroF : h.pairing (exceptional R.e R.d) (p • R.F + exceptional R.e R.c) = 0 := by
    simp [exceptional_pair, R.orthogonalF]
  have zeroV : h.pairing (exceptional R.e R.c) (p • R.V + exceptional R.e R.d) = 0 := by
    simp [exceptional_pair, R.orthogonalV]
  rw [map_add, map_nsmul, nsmul_eq_mul, h.pairing_comm (exceptional R.e R.d)
    (exceptional R.e R.c), exceptional_pair h R.e R.d] at zeroF
  rw [map_add, map_nsmul, nsmul_eq_mul, exceptional_pair h R.e R.c R.V] at zeroV
  simp only [R.sectionF, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at zeroF
  simp only [R.residual] at zeroV
  zify
  rw [mul_comm]
  exact mul_left_cancel₀ (show (p : ℤ) ≠ 0 by omega) (by omega)

theorem discrepancyBound :
    p * R.n R.o ≤ 2 * p + R.a R.o * R.n R.o := by
  have can := R.canonical
  rw [map_add, map_nsmul, nsmul_eq_mul, R.expand] at can
  have adj := R.adj
  rw [R.square] at adj
  have pos : (0 : ℤ) ≤ (∑ i, R.a i * R.edge i R.o : ℕ) := Int.natCast_nonneg _
  zify
  linarith [mul_le_mul_of_nonneg_left
    (show (R.n R.o : ℤ) - 2 ≤ row h (R.e R.o) R.K by omega) (Int.natCast_nonneg p)]

theorem sectionIdentity :
    (R.m R.o - 1) * R.n R.o + 2 =
      2 * R.genus + (p - 1) * (R.b + R.v R.o) + ∑ i, R.m i * R.edge i R.o := by
  have eq := R.formula
  rw [map_add, map_add, map_nsmul, nsmul_eq_mul, map_add, R.sectionF, ite_eq_left rfl,
    R.residual, R.expand] at eq
  have adj := R.adj
  rw [R.square] at adj
  have pos := R.positive
  zify [show 1 ≤ R.m R.o by omega]
  push_cast at eq
  linarith

/-- Pass from the signed intersection equations to the numerical section argument. -/
@[expose] def data (hp : 0 < p) : SectionData p ι where
  o := R.o
  b := R.b
  genus := R.genus
  n := R.n
  a := R.a
  c := R.c
  d := R.d
  m := R.m
  v := R.v
  edge := R.edge
  diagonal i := by unfold ExceptionalData.edge; have := R.negative i; omega
  connected j := by
    induction R.connected j with
    | refl => exact .refl
    | tail _ step ih => exact .tail ih ((R.incidence _ _ step.1).mpr step.2)
  odd := R.odd
  negative i := by unfold ExceptionalData.n; have := R.negative i; omega
  moving := R.moving
  rest := R.rest
  positiveCoeff := R.positive
  fiberEq := R.generic
  balance := R.coefficients
  adjunction := R.discrepancyBound
  sectionEq := R.sectionIdentity
  rootCut := by simpa using R.cutEq R.o
  cut i j := by
    rw [R.cutEq]
    exact le_trans (Finset.single_le_sum (f := fun l ↦ R.c l * R.edge l j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) (Nat.le_add_left _ _)
  projection := R.mixed hp

end NumericalResolution
end Surfaces.Red
