/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.RankOneResolution

/-! # The numerical rank-one setup from the conductors of Lemma 7.3 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface Surfaces.Red.Modification
open Surfaces.Eff.Family TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {p : ℕ}
  {R : RuledModel A.regular} {Z : Scheme.{u}} [Z.Over (Spec (.of k))]
  [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [IsProper (Z ↘ Spec (.of k))]

/-- Target-side inputs. C represents the transported first conductor and D the
geometric conductor divided by p − 1. The comparison is on the normal target. -/
structure ConductorData (k : Type u) [Field k] (Z : Scheme.{u}) [Z.Over (Spec (.of k))]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] (p : ℕ) where
  pic : Module.rank ℤ (NeronSeveri (Z ↘ Spec (.of k))) = 1
  cart : Exceptional.CartierMultiples Z
  Q : Scheme.CartierDivisor Z
  ample : Q.toLineBundleClass.IsAmple
  C : SchemeWeilDivisor Z
  D : SchemeWeilDivisor Z
  effective : 0 ≤ C
  nonzero : C ≠ 0
  mult : Q.toWeilDivisor = (2 * (p : ℤ)) • C
  compare : C ≤ D
  boundary : BoundaryFormula k p 1 D

/-- The target data on a minimal resolution. -/
structure Resolved (s : ConductorData k Z p) (μ : A.X ⟶ Z) [IsModification μ]
    (H : SchemeWeilDivisor A.X) where
  over : μ ≫ Z ↘ Spec (.of k) = A.X ↘ Spec (.of k)
  minimal : A.NoExceptionalFirstKind μ
  rep : A.regular.line H = pullback μ s.Q.toLineBundleClass
  E : SchemeWeilDivisor A.X
  cycle : CanonicalCycle A.regular μ p A.K (strict μ s.D) E 1

theorem ConductorData.resolve (s : ConductorData k Z p) (theory : ResolutionTheory k)
    (dim : topologicalKrullDim Z = 2)
    (constants : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k Z)) :
    ∃ (A : Model k) (μ : A.X ⟶ Z) (_ : IsModification μ) (H : SchemeWeilDivisor A.X),
      Nonempty (Resolved s μ H) := by
  obtain ⟨A, μ, modif, H, E, over, minimal, rep, cycle⟩ :=
    resolutionOfSetup theory dim s.Q.toLineBundleClass s.ample constants s.boundary
  exact ⟨A, μ, modif, H, ⟨⟨over, minimal, rep, E, cycle⟩⟩⟩

namespace Resolved

variable {μ : A.X ⟶ Z} [IsModification μ] {H : SchemeWeilDivisor A.X}
  {s : ConductorData k Z p} (r : Resolved s μ H)

include r

theorem square : A.regular.pairing H H = 2 * (p : ℤ) * A.regular.pairing (strict μ s.C) H :=
  polarizationSquare (Z ↘ Spec (.of k)) r.rep s.mult

theorem big (hp : 0 < p) : 0 < A.regular.pairing H H :=
  polarizationBig (Z ↘ Spec (.of k)) r.rep s.mult s.ample s.effective s.nonzero hp

omit [IsProper (Z ↘ Spec (.of k))] in
theorem canonical (W : SchemeWeilDivisor A.X) :
    -A.regular.pairing W A.K =
      ((p - 1 : ℕ) : ℤ) * A.regular.pairing W (strict μ s.D) + A.regular.pairing W r.E := by
  have z := numTrivial_pair A.regular (A := A.K + ((p - 1) • strict μ s.D + r.E))
    (r.cycle.canonical.symm ▸ r.cycle.num) W
  rw [pairing_comm, map_add, map_add, map_nsmul, nsmul_eq_mul] at z
  exact neg_eq_of_add_eq_zero_right z

omit [IsProper (Z ↘ Spec (.of k))] in
theorem canonicalDegree (hp : 1 ≤ p) :
    -A.regular.pairing A.K H = (p - 1 : ℤ) * A.regular.pairing (strict μ s.D) H := by
  rw [pairing_comm, r.canonical, pairing_comm A.regular H r.E,
    discrepancyOrthogonal r.rep r.cycle.exceptional, add_zero, pairing_comm A.regular H,
    Nat.cast_sub hp, Nat.cast_one]

omit [IsProper (Z ↘ Spec (.of k))] in
theorem comparison :
    A.regular.pairing (strict μ s.C) H ≤ A.regular.pairing (strict μ s.D) H := by
  have h := pair_nonneg A.regular (strict_effective μ (sub_nonneg.mpr s.compare))
    (nefOfPullback r.rep s.ample)
  rwa [map_sub, map_sub, LinearMap.sub_apply, sub_nonneg] at h

theorem lower (hp : 1 ≤ p) :
    A.regular.pairing H H * (p - 1 : ℤ) ≤ 2 * p * (-A.regular.pairing A.K H) := by
  rw [r.square, r.canonicalDegree hp, mul_assoc, mul_comm (A.regular.pairing _ H)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r.comparison (by omega))
    (by positivity)

theorem anticanonical (hp : 1 < p) : 0 < -A.regular.pairing A.K H := by
  have h := mul_pos (r.big (by omega)) (show 0 < (p - 1 : ℤ) by omega)
  exact pos_of_mul_pos_right (h.trans_le (r.lower hp.le)) (by positivity)

end Resolved

variable {μ : A.X ⟶ Z} [IsModification μ] {s : ConductorData k Z R.p}
  (r : Resolved s μ R.H)

include r

/-- Pull back a Cartier multiple of the geometric conductor. The signed exceptional
remainder is effective by minimality and negativity on the exceptional locus. -/
theorem exceptionalCorrection (hp : 1 ≤ R.p) :
    ∃ (d : ℤ) (V U : SchemeWeilDivisor A.X) (L : LineBundleClass Z),
      0 < d ∧ A.regular.line V = pullback μ L ∧ Exceptional.Supported μ U ∧ 0 ≤ U ∧
      ∀ W, -d * A.regular.pairing W A.K =
        (R.p - 1 : ℤ) * A.regular.pairing W V + A.regular.pairing W U := by
  obtain ⟨d, Q, pos, eq⟩ := cartierMultiple s.cart s.D
  obtain ⟨J, supp, lift⟩ := liftCartier (Z ↘ Spec (.of k)) μ Q
  rw [eq, map_smul] at lift
  let V := d • strict μ s.D + J
  let U := d • r.E - (R.p - 1 : ℤ) • J
  have support : Exceptional.Supported μ U := by
    intro i hi
    by_contra out
    have z : r.E i = 0 := Finsupp.notMem_support_iff.mp
      (fun h ↦ out (r.cycle.exceptional i h))
    have j : J i = 0 := Finsupp.notMem_support_iff.mp (fun h ↦ out (supp i h))
    exact Finsupp.mem_support_iff.mp hi (by simp [U, z, j])
  have formula (W) : -d * A.regular.pairing W A.K =
      (R.p - 1 : ℤ) * A.regular.pairing W V + A.regular.pairing W U := by
    have h := r.canonical W
    rw [Nat.cast_sub hp, Nat.cast_one] at h
    simp only [V, U, map_add, map_sub, map_smul, smul_eq_mul]
    linarith only [congrArg (d * ·) h]
  refine ⟨d, V, U, Q.toLineBundleClass, pos, lift, support, ?_, formula⟩
  apply Finsupp.le_def.mpr
  apply exceptional_effective A.regular ⟨s.Q.toLineBundleClass, s.ample⟩ support
  intro i hi
  have cl := support i hi
  have z : row A.regular i V = 0 := (Exceptional.contracted (σ := μ) ⟨i, cl⟩).zero lift
  have h := formula (primeDiv i)
  change -d * row A.regular i A.K = (R.p - 1 : ℤ) * row A.regular i V + row A.regular i U at h
  rw [z, mul_zero, zero_add] at h
  exact h ▸ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pos.le) (r.cycle.min i cl)

private theorem proportional (hp : 0 < R.p) {L : LineBundleClass Z}
    {V : SchemeWeilDivisor A.X} (lift : A.regular.line V = pullback μ L)
    (W : SchemeWeilDivisor A.X) :
    A.regular.pairing R.H R.H * A.regular.pairing W V =
      A.regular.pairing R.H V * A.regular.pairing W R.H := by
  obtain ⟨a, b, ne, eq⟩ := pullbackRankOneOfPicardNumber (R := R) r.over r.rep s.pic
    (r.big hp) L V lift
  apply mul_left_cancel₀ ne
  rw [pairing_comm A.regular W V, pairing_comm A.regular R.H V,
    pairing_comm A.regular W R.H, mul_left_comm, eq W, ← mul_assoc a, eq R.H]
  ring

/-- Clear the numerical pullback coefficient using h = H² and M = −K·H.
The resulting discrepancy has denominator d h and numerator d M. -/
theorem discrepancyOfSetup (hp : 1 ≤ R.p) :
    ∃ δ : Discrepancy R, Exceptional.Supported μ δ.U := by
  obtain ⟨d, V, U, L, pos, lift, support, eff, eq⟩ := exceptionalCorrection r hp
  let h := A.regular.pairing R.H R.H
  let M := -A.regular.pairing A.K R.H
  have big : 0 < h := r.big hp
  have rel : d * M = (R.p - 1 : ℤ) * A.regular.pairing R.H V := by
    have b := eq R.H
    rw [pairing_comm A.regular R.H A.K, pairing_comm A.regular R.H U,
      discrepancyOrthogonal r.rep support, add_zero] at b
    unfold M
    linarith only [b]
  have lower : d * h * (R.p - 1 : ℤ) ≤ 2 * R.p * (d * M) := by
    unfold h M
    linarith only [mul_le_mul_of_nonneg_left (r.lower hp) pos.le]
  have formula (W) : -(d * h) * A.regular.pairing W A.K =
      d * M * A.regular.pairing W R.H + A.regular.pairing W (h • U) := by
    rw [map_smul, smul_eq_mul, rel]
    have proj : h * A.regular.pairing W V =
        A.regular.pairing R.H V * A.regular.pairing W R.H := proportional r hp lift W
    linarith only [congrArg (h * ·) (eq W), congrArg ((R.p - 1 : ℤ) * ·) proj]
  refine ⟨⟨d * h, d * M, h • U, mul_pos pos big, smul_nonneg big.le eff, lower, formula⟩, ?_⟩
  intro i hi
  apply support
  contrapose hi
  exact Finsupp.notMem_support_iff.mpr (by
    change (h • U) i = 0
    rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hi, smul_zero])

omit r [IsProper (Z ↘ Spec (.of k))] [Z.Over (Spec (.of k))] [AlgebraicGeometry.IsIntegral Z]
  [IsNormalScheme Z] [AlgebraicGeometry.IsNoetherian Z] in
theorem slopeOfDiscrepancy {L : LineBundleClass Z}
    (rep : A.regular.line R.H = pullback μ L) (δ : Discrepancy R)
    (support : Exceptional.Supported μ δ.U) (canonical : R.K = A.K)
    (fib : R.IsFibre R.F) (big : 0 < A.regular.pairing R.H R.H) :
    (-A.regular.pairing R.K R.H) * A.regular.pairing R.F R.H ≤
      2 * A.regular.pairing R.H R.H := by
  have m := δ.formula R.H
  rw [pairing_comm A.regular R.H A.K, pairing_comm A.regular R.H δ.U,
    discrepancyOrthogonal rep support, add_zero] at m
  have nn : 0 ≤ A.regular.pairing R.F δ.U := by
    rw [R.fibrePair fib]
    exact fiberDegree_nonneg _ (fun i ↦ δ.effective i)
  have low : δ.m * A.regular.pairing R.F R.H ≤ 2 * δ.n := by
    linarith only [fibreEquation δ fib canonical, nn]
  rw [canonical]
  apply le_of_mul_le_mul_left _ δ.positive
  linarith only [congrArg (· * A.regular.pairing R.F R.H) m,
    mul_le_mul_of_nonneg_left low big.le]

variable [CharP k R.p] (seven : 7 ≤ R.p) (canonical : R.K = A.K) (fib : R.IsFibre R.F)

include seven canonical fib in
/-- All five fields of RankOne follow from the conductor data on the resolution. -/
theorem rankOneOfSetup : R.RankOne := by
  obtain ⟨δ, support⟩ := discrepancyOfSetup r (by omega)
  refine ⟨CharP.char_is_prime_of_two_le k R.p (by omega), by omega,
    ⟨_, r.square⟩, ?_, slopeOfDiscrepancy r.rep δ support canonical fib (r.big (by omega))⟩
  rw [canonical]
  exact ⟨_, r.canonicalDegree (by omega)⟩

variable [IsAlgClosed k] (large : 13 ≤ R.p)

include large canonical fib in
theorem rulingOfSetup :
    ∃ j, horizontals μ R = {j} ∧ horizontalDegree (onPrime R.ruling.g j) = 1 ∧
      IsIso (onPrime R.ruling.g j) ∧
      Alternatives {R.data with b := (-A.regular.entry j j).toNat} := by
  obtain ⟨δ, _⟩ := discrepancyOfSetup r (by omega)
  exact rulingLemma δ fib canonical (nefOfPullback r.rep s.ample) (r.big (by omega))
    r.rep large (CharP.char_is_prime_of_two_le k R.p (by omega)) ⟨_, r.square⟩
    r.over s.pic s.cart

end Surfaces.Geonormal.PointSequence
