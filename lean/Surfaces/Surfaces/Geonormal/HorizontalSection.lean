/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.PicardNumber
public import Surfaces.Eff.MovingSection
public import Surfaces.Eff.NefIntersections
public import Surfaces.Eff.Sections

/-! # The horizontal exceptional section in Lemma 7.4 -/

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

/-- Exceptional primes whose generic points map to the generic point of the base. -/
def horizontals (μ : A.X ⟶ Z) [IsModification μ] (R : RuledModel A.regular) :
    Finset (CodimensionOnePoint A.X) := by
  classical
  exact (finite_exceptional A.regular μ).toFinset.filter
    fun i ↦ ¬ IsClosed {R.ruling.g (i : A.X)}

variable [IsModification μ]

theorem mem_horizontals (i : CodimensionOnePoint A.X) :
    i ∈ horizontals μ R ↔ IsClosed {μ (i : A.X)} ∧ ¬ IsClosed {R.ruling.g (i : A.X)} := by
  classical
  simp [horizontals]

/-- Existence needs neither a chosen section nor a sequence of blowups. -/
theorem horizontalExists [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    [LocallyOfFiniteType q] (over : μ ≫ q = A.X ↘ Spec (.of k))
    (rep : A.regular.line R.H = pullback μ M) (pic : Module.rank ℤ (NeronSeveri q) = 1)
    (cart : Exceptional.CartierMultiples Z) (fib : R.IsFibre R.F)
    (sq : A.regular.pairing R.F R.F = 0) (big : 0 < A.regular.pairing R.H R.H)
    (pos : 0 < A.regular.pairing R.F R.H) : (horizontals μ R).Nonempty := by
  by_contra empty
  let V := A.regular.pairing R.H R.H • R.F - A.regular.pairing R.F R.H • R.H
  have hz : A.regular.pairing R.H V = 0 := by
    rw [pairing_comm]
    simp only [V, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      mul_comm, sub_self]
  have he (i : CodimensionOnePoint A.X) (hi : IsClosed {μ (i : A.X)}) :
      row A.regular i V = 0 := by
    have cl : IsClosed {R.ruling.g (i : A.X)} := by
      by_contra h
      exact empty ⟨i, (mem_horizontals i).mpr ⟨hi, h⟩⟩
    obtain ⟨_, line, _⟩ := fib
    have a : row A.regular i R.H = 0 := (Exceptional.contracted (σ := μ) ⟨i, hi⟩).zero rep
    have b := flat_vertical A.regular R.ruling.base cl line
    simp [V, a, b]
  have z := numericalZero q cart (pullbackRankOneOfPicardNumber over rep pic big) hz he R.F
  simp only [V, map_sub, map_smul, smul_eq_mul, sq, mul_zero, zero_sub, neg_eq_zero] at z
  exact (mul_pos pos pos).ne' z

/-- An integral form of the index inequality for a big nef class. -/
theorem rulingIndex (canonical : R.K = A.K) (nef : ∀ i, 0 ≤ row A.regular i R.H)
    (big : 0 < A.regular.pairing R.H R.H) (D : SchemeWeilDivisor A.X) :
    A.regular.pairing R.H R.H * A.regular.pairing D D ≤ (A.regular.pairing D R.H)^2 := by
  obtain ⟨T, test⟩ := R.ruling.test A.regular
  rw [canonical] at test
  have pos := test.nef_positive A.serre nef (by
    intro h
    rw [h, LinearMap.zero_apply] at big
    exact lt_irrefl _ big)
  have orth (U) (hu : A.regular.pairing U R.H = 0) : A.regular.pairing U U ≤ 0 := by
    let W := A.regular.pairing R.H T • U - A.regular.pairing U T • R.H
    have hw : A.regular.pairing W T = 0 := by
      simp only [W, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have h := test.hodge A.serre hw
    simp only [W, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      pairing_comm A.regular R.H U, hu, mul_zero, sub_zero, zero_sub, mul_neg, sub_neg_eq_add] at h
    by_contra! hi
    nlinarith only [h, mul_pos (mul_pos pos pos) hi,
      mul_nonneg (sq_nonneg (A.regular.pairing U T)) big.le]
  let W := A.regular.pairing R.H R.H • D - A.regular.pairing D R.H • R.H
  have hw : A.regular.pairing W R.H = 0 := by
    simp only [W, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have h := orth W hw
  simp only [W, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    pairing_comm A.regular R.H D] at h
  apply le_of_mul_le_mul_left _ big
  linarith only [h]

/-- The numerical anticanonical decomposition of Lemma 7.3(4), with denominators
cleared. Only effectivity of the correction is needed for the degree estimate. -/
structure Discrepancy (R : RuledModel A.regular) where
  n : ℤ
  m : ℤ
  U : SchemeWeilDivisor A.X
  positive : 0 < n
  effective : 0 ≤ U
  lower : n * (R.p - 1 : ℤ) ≤ 2 * R.p * m
  formula : ∀ W, -n * A.regular.pairing W A.K =
    m * A.regular.pairing W R.H + A.regular.pairing W U

variable (δ : Discrepancy R) (fib : R.IsFibre R.F)
  (canonical : R.K = A.K) (rep : A.regular.line R.H = pullback μ M)

include fib in
theorem horizontalPositive (i) (hi : i ∈ horizontals μ R) : 1 ≤ row A.regular i R.F := by
  rw [row, pairing_comm, R.fibrePair fib, fiberDegree_prime]
  have ne : horizontalDegree (onPrime R.ruling.g i) ≠ 0 := by
    intro z
    have e : 0 ≤ primeDiv i := Finsupp.single_nonneg.mpr zero_le_one
    exact ((mem_horizontals i).mp hi).2 (closed_of_fiberDegree_zero A.regular R.ruling.base
      R.ruling.ample (D := primeDiv i) (fun j ↦ e j) (by rw [fiberDegree_prime, z]; rfl)
      (by simp [primeDiv]))
  omega

include δ fib canonical in
theorem fibreEquation :
    δ.m * A.regular.pairing R.F R.H + A.regular.pairing R.F δ.U = 2 * δ.n := by
  rw [← δ.formula, R.fibrePair fib, ← canonical,
    R.ruling.degree (by rw [canonical]; exact A.serre)]
  ring

include δ rep in
theorem discrepancyBound [IsAlgClosed k] (i : CodimensionOnePoint A.X)
    (hi : IsClosed {μ (i : A.X)}) :
    -(2 * δ.n) ≤ (δ.n - δ.U i) * A.regular.entry i i := by
  have eq := δ.formula (primeDiv i)
  have z : row A.regular i R.H = 0 := (Exceptional.contracted (σ := μ) ⟨i, hi⟩).zero rep
  change -δ.n * row A.regular i A.K = δ.m * row A.regular i R.H + row A.regular i δ.U at eq
  rw [z, mul_zero, zero_add] at eq
  have adj := A.serre.adjunction i
  rw [weightOne] at adj
  have le := row_lower A.regular (fun j ↦ δ.effective j) i
  linarith only [eq, le, congrArg (δ.n * ·) adj,
    mul_nonneg δ.positive.le (Int.natCast_nonneg (curveGenus k i))]

private theorem slope {n m p a h u : ℤ} (hn : 0 < n) (hp : 13 ≤ p) (ha : 0 < a)
    (hh : 2 * p ≤ h) (lower : n * (p - 1) ≤ 2 * p * m) (hu : 0 ≤ u)
    (eq : m * a + u = 2 * n) : a ≤ 4 ∧ 2 * n * a < m * h := by
  have hm : 0 < m := pos_of_mul_pos_right
    ((mul_pos hn (show 0 < p - 1 by omega)).trans_le lower) (by omega)
  have bound : a ≤ 4 := by
    by_contra! high
    have bad : 5 * m ≤ 2 * n := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left bad (show 0 ≤ 2 * p by omega),
      mul_pos hn (show 0 < p - 5 by omega), lower]
  refine ⟨bound, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hh hm.le, lower,
    mul_pos hn (show 0 < p - 1 - 2 * a by omega)]

variable [IsAlgClosed k] (nef : ∀ i, 0 ≤ row A.regular i R.H)
  (big : 0 < A.regular.pairing R.H R.H) (sq : A.regular.pairing R.F R.F = 0)
  (pos : 0 < A.regular.pairing R.F R.H)
  (large : 13 ≤ R.p) (size : 2 * (R.p : ℤ) ≤ A.regular.pairing R.H R.H)

include δ fib canonical rep nef big sq pos large size in
/-- The integral correction C has coefficient max(n − Uᵢ, 0) on each horizontal
exceptional prime. Applying the index inequality to 2nF + C bounds the total degree. -/
theorem horizontalBound :
    (∑ i ∈ horizontals μ R, row A.regular i R.F) ≤ 1 := by
  classical
  let E := horizontals μ R
  let C : SchemeWeilDivisor A.X := Finsupp.onFinset E
    (fun i ↦ if i ∈ E then max (δ.n - δ.U i) 0 else 0)
    (by intro i hi; by_contra h; simp [h] at hi)
  have coeff (i) (hi : i ∈ E) : C i = max (δ.n - δ.U i) 0 := by simp [C, hi]
  have eff (i) : 0 ≤ C i := by simp [C]; split <;> simp
  have sub : C.support ⊆ E := by
    intro i hi
    by_contra h
    exact Finsupp.mem_support_iff.mp hi (by simp [C, h])
  have orth : A.regular.pairing C R.H = 0 := by
    rw [expand_left]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have cl := ((mem_horizontals i).mp (sub hi)).1
    rw [(Exceptional.contracted (σ := μ) ⟨i, cl⟩).zero rep, mul_zero]
  have low : -(2 * δ.n) * A.regular.pairing C R.F ≤ A.regular.pairing C C := by
    rw [expand_left, expand_left, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have mem := sub hi
    have d := horizontalPositive fib i mem
    have co := coeff i mem
    have nz := Finsupp.mem_support_iff.mp hi
    have val : C i = δ.n - δ.U i := by omega
    have b := discrepancyBound δ rep i (((mem_horizontals i).mp mem).1)
    rw [← val] at b
    have le := b.trans (row_lower A.regular eff i)
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (eff i)
    have := mul_le_mul_of_nonpos_left d (show -(2 * δ.n) ≤ 0 by linarith [δ.positive])
    linarith only [this, le]
  have add : δ.n * (∑ i ∈ E, row A.regular i R.F) ≤
      A.regular.pairing C R.F + A.regular.pairing R.F δ.U := by
    rw [pairing_comm A.regular R.F δ.U, ← LinearMap.add_apply, ← map_add, expand_left,
      Finset.mul_sum]
    have incl : E ⊆ (C + δ.U).support := by
      intro i hi
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, coeff i hi]
      have := δ.positive
      omega
    refine le_trans (Finset.sum_le_sum (s := E) (g := fun i ↦ (C + δ.U) i *
      row A.regular i R.F) ?_) (Finset.sum_le_sum_of_subset_of_nonneg incl ?_)
    · intro i hi
      rw [Finsupp.add_apply, coeff i hi]
      exact mul_le_mul_of_nonneg_right (by omega) (by have := horizontalPositive fib i hi; omega)
    · intro i _ _
      rw [Finsupp.add_apply, row, pairing_comm, R.fibrePair fib, fiberDegree_prime]
      exact mul_nonneg (add_nonneg (eff i) (δ.effective i)) (Int.natCast_nonneg _)
  have eq := fibreEquation δ fib canonical
  have nn : 0 ≤ A.regular.pairing R.F δ.U := by
    rw [R.fibrePair fib]
    exact fiberDegree_nonneg _ (fun i ↦ δ.effective i)
  have gap := (slope δ.positive (by exact_mod_cast large) pos size δ.lower nn eq).2
  have hi := rulingIndex canonical nef big ((2 * δ.n) • R.F + C)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    sq, orth, pairing_comm A.regular R.F C, mul_zero, add_zero, zero_add] at hi
  change (∑ i ∈ E, row A.regular i R.F) ≤ 1
  by_contra! bad
  have lb : δ.m * A.regular.pairing R.F R.H ≤ A.regular.pairing C R.F := by
    linarith only [eq, add, mul_le_mul_of_nonneg_left
      (show 2 ≤ ∑ i ∈ E, row A.regular i R.F by omega) δ.positive.le]
  have np := δ.positive
  linarith only [hi, mul_le_mul_of_nonneg_left low big.le,
    mul_le_mul_of_nonneg_left lb (mul_pos (show 0 < 2 * δ.n by omega) big).le,
    mul_lt_mul_of_pos_left gap (mul_pos (show 0 < 2 * δ.n by omega) pos)]

omit [IsAlgClosed k] in
include fib in
theorem fibreSquare : A.regular.pairing R.F R.F = 0 := by
  obtain ⟨F, _, _, f⟩ := R.ruling.full A.regular
  have z := f.projection R.F
  rw [R.fibrePair fib, f.vertical] at z
  rw [R.fibrePair fib]
  exact (mul_eq_zero.mp z.symm).resolve_right f.positive.ne'

omit [IsAlgClosed k] in
include fib canonical nef big in
theorem fibrePositive : 0 < A.regular.pairing R.F R.H := by
  obtain ⟨T, test⟩ := R.ruling.test A.regular
  rw [canonical] at test
  have orient := test.nef_positive A.serre nef (by
    intro h
    rw [h, LinearMap.zero_apply] at big
    exact lt_irrefl _ big)
  rw [pairing_comm]
  apply test.big_nef_pair A.serre big orient
  · intro i
    rw [row, pairing_comm, R.fibrePair fib, fiberDegree_prime]
    exact Int.natCast_nonneg _
  · intro h
    have z := R.fibrePair fib R.K
    rw [h, LinearMap.zero_apply, R.ruling.degree (by rw [canonical]; exact A.serre)] at z
    contradiction

omit [IsAlgClosed k] in
include δ fib canonical nef big large size in
/-- The fibre equation and the lower bound on the anticanonical slope give a ≤ 4. -/
theorem fibreDegreeLeFour : A.regular.pairing R.F R.H ≤ 4 := by
  have nn : 0 ≤ A.regular.pairing R.F δ.U := by
    rw [R.fibrePair fib]
    exact fiberDegree_nonneg _ (fun i ↦ δ.effective i)
  exact (slope δ.positive (by exact_mod_cast large) (fibrePositive fib canonical nef big)
    size δ.lower nn (fibreEquation δ fib canonical)).1

variable [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [LocallyOfFiniteType q]
  (over : μ ≫ q = A.X ↘ Spec (.of k)) (pic : Module.rank ℤ (NeronSeveri q) = 1)
  (cart : Exceptional.CartierMultiples Z)

include δ fib canonical rep nef big large size over pic cart in
/-- The horizontal exceptional locus is a single prime, mapping isomorphically to the base. -/
theorem horizontalSection :
    ∃ i, horizontals μ R = {i} ∧ horizontalDegree (onPrime R.ruling.g i) = 1 ∧
      IsIso (onPrime R.ruling.g i) := by
  classical
  have sq := fibreSquare fib
  have pos := fibrePositive fib canonical nef big
  obtain ⟨i, hi⟩ := horizontalExists over rep pic cart fib sq big pos
  have bound := horizontalBound δ fib canonical rep nef big sq pos large size
  have count : (horizontals μ R).card ≤ 1 := by
    have le := Finset.sum_le_sum (s := horizontals μ R) (horizontalPositive fib)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at le
    omega
  have single : horizontals μ R = {i} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi)
      (by simpa using count)).symm
  have lo := horizontalPositive fib i hi
  rw [single, Finset.sum_singleton] at bound
  have eq := le_antisymm bound lo
  rw [row, pairing_comm, R.fibrePair fib, fiberDegree_prime] at eq
  have one : horizontalDegree (onPrime R.ruling.g i) = 1 := by exact_mod_cast eq
  exact ⟨i, single, one, section_iso A.regular R.ruling.base one⟩

variable (g : BaseInputs t R S P) (rank : R.RankOne)
  (prime : ∃ j, R.A = primeDiv j)
  (ample : ∀ i : CodimensionOnePoint A.X, ¬ IsClosed {μ (i : A.X)} →
    0 < row A.regular i R.H)

include δ rep large over pic cart g rank prime ample

/-- Identify the prime section in the contraction data with the section of Lemma 7.4. -/
theorem sectionOnlyOfDiscrepancy (i : CodimensionOnePoint A.X) (cl : IsClosed {μ (i : A.X)})
    (dom : ¬ IsClosed {R.ruling.g (i : A.X)}) : R.A = Finsupp.single i 1 := by
  obtain ⟨j, hj⟩ := prime
  have exc : IsClosed {μ (j : A.X)} := by
    by_contra h
    have eq := g.orthogonal
    rw [hj] at eq
    exact (ample j h).ne' eq
  have hor : ¬ IsClosed {R.ruling.g (j : A.X)} := by
    intro h
    obtain ⟨_, line, _⟩ := g.fibre
    have z := flat_vertical A.regular R.ruling.base h line
    have d := R.fibrePair g.fibre R.A
    rw [g.sectionDegree, hj, pairing_comm] at d
    exact zero_ne_one (z.symm.trans d)
  obtain ⟨a, single, _⟩ := horizontalSection δ g.fibre g.canonical rep g.nef g.big large
    (Int.le_of_dvd g.big rank.hDvd) over pic cart
  have uniq (l) (hl : l ∈ horizontals μ R) : l = a := by simpa [single] using hl
  have eq := (uniq j ((mem_horizontals j).mpr ⟨exc, hor⟩)).trans
    (uniq i ((mem_horizontals i).mpr ⟨cl, dom⟩)).symm
  exact eq ▸ hj

variable (span : SectionFibreSpan B S P) (minimal : A.NoExceptionalFirstKind μ)
include span minimal

theorem contractedOfDiscrepancy : ContractedComponents t R :=
  contractedOfPicardNumber over rep pic cart g span
    (sectionOnlyOfDiscrepancy δ rep large over pic cart g rank prime ample) minimal

/-- For p ≥ 13, Proposition 7.5 needs no separate horizontal uniqueness assumption. -/
theorem excludedOfDiscrepancy (cases : Alternatives R.data) {n : ℕ}
    (lattice : (assembled g (localFibres g span
      (contractedOfDiscrepancy δ rep large over pic cart g rank prime ample
        span minimal))).Lattice n)
    (double : (assembled g (localFibres g span
      (contractedOfDiscrepancy δ rep large over pic cart g rank prime ample
        span minimal))).CoverGeometry) :
    False :=
  excludedOfPicardNumber over rep pic cart g span
    (sectionOnlyOfDiscrepancy δ rep large over pic cart g rank prime ample) minimal
    rank cases lattice double

end Surfaces.Geonormal.PointSequence
