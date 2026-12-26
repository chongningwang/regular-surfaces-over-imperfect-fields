/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.HorizontalSection
import all Surfaces.Geonormal.RulingGeometry

/-! # The numerical alternatives in Lemma 7.4 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k}
  {t : PointSequence A B} {D : SchemeWeilDivisor A.X}
  {R : RuledModel A.regular} {S P : SchemeWeilDivisor B.X}

open Family TauCeti.AlgebraicGeometry.LineBundleClass

variable {Z : Scheme.{u}} {μ : A.X ⟶ Z} {q : Z ⟶ Spec (.of k)}
  {M : LineBundleClass Z}

private theorem firstMultiple {p h : ℤ} (pos : 0 < h) (dvd : 2 * p ∣ h)
    (small : h < 4 * p) : h = 2 * p := by
  have le := Int.le_of_dvd pos dvd
  by_contra ne
  have := Int.le_of_dvd (show 0 < h - 2 * p by omega) (dvd_sub dvd (dvd_refl _))
  omega

/-- With a ≥ 3 the two bounds on the section's negative square leave only
the small characteristics in the statement of Lemma 7.4. -/
private theorem classify {p : ℕ} {a h w : ℤ} (prime : p.Prime) (large : 13 ≤ p)
    (pos : 0 < h) (dvd : 2 * (p : ℤ) ∣ h) (bound : a ≤ 4)
    (index : h ≤ a ^ 2 * w) (upper : (a * (p - 1 : ℤ) - 2 * p) * w ≤ 4 * p) :
    a ≤ 2 ∨ (a = 3 ∧ (p = 13 ∨ p = 17) ∧ h = 2 * p) ∨
      (a = 4 ∧ p = 13 ∧ h = 26 ∧ w = 2) := by
  have size := Int.le_of_dvd pos dvd
  rcases show a ≤ 2 ∨ a = 3 ∨ a = 4 by omega with low | rfl | rfl
  · exact .inl low
  · norm_num at index upper
    have five : w ≤ 5 := by
      by_contra! bad
      linarith only [upper, mul_le_mul_of_nonneg_left bad (show 0 ≤ (p : ℤ) - 3 by omega),
        show 13 ≤ (p : ℤ) by omega]
    have small : p < 19 := by
      by_contra! high
      have ge : 5 ≤ w := by omega
      linarith only [upper, mul_le_mul_of_nonneg_left ge (show 0 ≤ (p : ℤ) - 3 by omega),
        show 19 ≤ (p : ℤ) by omega]
    have cases : p = 13 ∨ p = 17 := by
      interval_cases p <;> first | decide | exact absurd prime (by decide)
    exact .inr (.inl ⟨rfl, cases, firstMultiple pos dvd (by omega)⟩)
  · norm_num at index upper
    have two : w ≤ 2 := by
      by_contra! bad
      linarith only [upper, mul_le_mul_of_nonneg_left bad (show 0 ≤ 2 * (p : ℤ) - 4 by omega),
        show 13 ≤ (p : ℤ) by omega]
    have small : p ≤ 16 := by omega
    have only : p = 13 := by
      interval_cases p <;> first | rfl | exact absurd prime (by decide)
    have := firstMultiple pos dvd (by omega)
    exact .inr (.inr ⟨rfl, only, by omega, by omega⟩)

variable (δ : Discrepancy R) (fib : R.IsFibre R.F) (canonical : R.K = A.K)
  (nef : ∀ i, 0 ≤ row A.regular i R.H) (big : 0 < A.regular.pairing R.H R.H)
  (rep : A.regular.line R.H = pullback μ M)
  {i : CodimensionOnePoint A.X} (exc : IsClosed {μ (i : A.X)})
  (one : horizontalDegree (onPrime R.ruling.g i) = 1)

include fib canonical nef big one in
/-- Apply Hodge index to hF + a²A. This avoids dividing by the negative square of A. -/
theorem sectionIndex (orth : row A.regular i R.H = 0) :
    A.regular.pairing R.H R.H ≤ (A.regular.pairing R.F R.H)^2 * (-A.regular.entry i i) := by
  let h := A.regular.pairing R.H R.H
  let a := A.regular.pairing R.F R.H
  have d : A.regular.pairing R.F (primeDiv i) = 1 := by
    rw [R.fibrePair fib, fiberDegree_prime, one, Nat.cast_one]
  have z : A.regular.pairing (primeDiv i) R.H = 0 := orth
  have s : A.regular.pairing (primeDiv i) (primeDiv i) = A.regular.entry i i := row_prime _ _ _
  have test := rulingIndex canonical nef big (h • R.F + a ^ 2 • primeDiv i)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    fibreSquare fib, pairing_comm A.regular (primeDiv i) R.F, d, z, s] at test
  have ha : 0 < a := fibrePositive fib canonical nef big
  apply le_of_mul_le_mul_left _ (mul_pos big (sq_pos_of_pos ha))
  dsimp [h, a] at *
  linarith only [test]

private theorem clearSlope {n m p a w u : ℤ} (hn : 0 < n) (hp : 0 < p) (ha : 0 < a)
    (hw : 0 < w) (lower : n * (p - 1) ≤ 2 * p * m)
    (degree : u ≤ 2 * n - m * a) (adj : -(2 * n) ≤ (n - u) * -w) :
    (a * (p - 1) - 2 * p) * w ≤ 4 * p := by
  have le : (m * a - n) * w ≤ 2 * n := by
    linarith only [adj, mul_le_mul_of_nonneg_right degree hw.le]
  apply le_of_mul_le_mul_left _ hn
  linarith only [mul_le_mul_of_nonneg_left le hp.le,
    mul_le_mul_of_nonneg_right lower (mul_pos ha hw).le]

variable [IsAlgClosed k] [IsModification μ] (large : 13 ≤ R.p) (prime : R.p.Prime)
  (dvd : 2 * (R.p : ℤ) ∣ A.regular.pairing R.H R.H)

include δ fib canonical nef big rep exc one large prime dvd in
theorem sectionAlternatives :
    Alternatives {R.data with b := (-A.regular.entry i i).toNat} := by
  have orth : row A.regular i R.H = 0 := (Exceptional.contracted (σ := μ) ⟨i, exc⟩).zero rep
  have index := sectionIndex fib canonical nef big one orth
  have hw := pos_of_mul_pos_right (big.trans_le index) (sq_nonneg _)
  have coeff := fiberDegree_bound R.ruling.g (D := δ.U) (fun j ↦ δ.effective j) i
  rw [one, Nat.cast_one, mul_one, ← R.fibrePair fib] at coeff
  have eq := fibreEquation δ fib canonical
  have bound := fibreDegreeLeFour δ fib canonical nef big large (Int.le_of_dvd big dvd)
  have upper := clearSlope δ.positive (show 0 < (R.p : ℤ) by omega)
    (fibrePositive fib canonical nef big) hw δ.lower
    (show δ.U i ≤ 2 * δ.n - δ.m * A.regular.pairing R.F R.H by omega)
    (by simpa using discrepancyBound δ rep i exc)
  have cases := classify prime large big dvd bound index upper
  simp only [Alternatives, RuledModel.data, degree]
  omega

variable [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [LocallyOfFiniteType q]
  (over : μ ≫ q = A.X ↘ Spec (.of k)) (pic : Module.rank ℤ (NeronSeveri q) = 1)
  (cart : Exceptional.CartierMultiples Z)

include δ fib canonical nef big rep large prime dvd over pic cart in
/-- Lemma 7.4. The numerical alternatives use the self-intersection of the section
found by the theorem, independently of the placeholder section in the ruling data. -/
theorem rulingLemma :
    ∃ j, horizontals μ R = {j} ∧ horizontalDegree (onPrime R.ruling.g j) = 1 ∧
      IsIso (onPrime R.ruling.g j) ∧
      Alternatives {R.data with b := (-A.regular.entry j j).toNat} := by
  obtain ⟨j, single, deg, iso⟩ := horizontalSection δ fib canonical rep nef big large
    (Int.le_of_dvd big dvd) over pic cart
  have cl := ((mem_horizontals (μ := μ) (R := R) j).mp (by simp [single])).1
  exact ⟨j, single, deg, iso, sectionAlternatives δ fib canonical nef big rep cl deg large
    prime dvd⟩

variable (g : BaseInputs t R S P) (rank : R.RankOne)
  (sectionPrime : ∃ j, R.A = primeDiv j)
  (ample : ∀ j : CodimensionOnePoint A.X, ¬ IsClosed {μ (j : A.X)} →
    0 < row A.regular j R.H)

include δ rep large over pic cart g rank sectionPrime ample

/-- Transfer the alternatives to the section chosen in the contraction data. -/
theorem alternativesOfDiscrepancy : Alternatives R.data := by
  obtain ⟨j, single, _, _, cases⟩ := rulingLemma δ g.fibre g.canonical g.nef g.big rep large
    rank.prime rank.hDvd over pic cart
  have mem := (mem_horizontals (μ := μ) (R := R) j).mp (by simp [single])
  have eq := sectionOnlyOfDiscrepancy δ rep large over pic cart g rank sectionPrime ample
    j mem.1 mem.2
  have b : R.data.b = (-A.regular.entry j j).toNat := by
    simp only [RuledModel.data, eq, pairing_single, one_mul]
  rw [← b] at cases
  exact cases

variable (span : SectionFibreSpan B S P) (minimal : A.NoExceptionalFirstKind μ)
include span minimal

/-- For p ≥ 13 both conclusions of Lemma 7.4 follow from the rank-one setup. -/
theorem excludedOfRulingLemma {n : ℕ}
    (lattice : (assembled g (localFibres g span
      (contractedOfDiscrepancy δ rep large over pic cart g rank sectionPrime ample
        span minimal))).Lattice n)
    (double : (assembled g (localFibres g span
      (contractedOfDiscrepancy δ rep large over pic cart g rank sectionPrime ample
        span minimal))).CoverGeometry) : False :=
  excludedOfDiscrepancy δ rep large over pic cart g rank sectionPrime ample span minimal
    (alternativesOfDiscrepancy δ rep large over pic cart g rank sectionPrime ample) lattice double

end Surfaces.Geonormal.PointSequence
