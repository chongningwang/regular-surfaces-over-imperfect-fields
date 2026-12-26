/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.RankOneSetup

/-! # Proposition 7.5 from the conductor data of Lemma 7.3 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface Surfaces.Red.Modification
open Surfaces.Eff.Family TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {t : PointSequence A B}
  {R : RuledModel A.regular} {S P : SchemeWeilDivisor B.X}

/-- Numerical generation on primes extends to arbitrary signed divisors. -/
theorem spanDivisors (span : SectionFibreSpan B S P) (D : SchemeWeilDivisor B.X) :
    ∃ x y : ℤ, ∀ W, B.regular.pairing D W = B.regular.pairing (x • S + y • P) W := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add D E hd he =>
    obtain ⟨x, y, d⟩ := hd
    obtain ⟨z, w, e⟩ := he
    refine ⟨x + z, y + w, fun W ↦ ?_⟩
    rw [map_add, LinearMap.add_apply, d, e, ← LinearMap.add_apply, ← map_add,
      add_smul, add_smul, add_add_add_comm]
  | single i m =>
    obtain ⟨x, y, eq⟩ := span i
    refine ⟨m * x, m * y, fun W ↦ ?_⟩
    have single : Finsupp.single i m = m • primeDiv i := by
      rw [primeDiv, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [single, ← smul_smul, ← smul_smul, ← smul_add, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply]
    exact congrArg (m • ·) (eq W)

variable {Z : Scheme.{u}} {μ : A.X ⟶ Z} [IsModification μ]

/-- What the contraction to the bundle still has to provide. The exceptional
section is the one selected by the ruling lemma. -/
structure SectionTower (μ : A.X ⟶ Z) [IsModification μ] (t : PointSequence A B)
    (R : RuledModel A.regular)
    (S P : SchemeWeilDivisor B.X) : Prop where
  canonical : R.K = A.K
  fibre : R.IsFibre R.F
  chosen : ∃ i ∈ horizontals μ R, R.A = primeDiv i
  sectionPull : R.A = t.total S
  fibrePull : R.F = t.total P
  adjunction : B.regular.pairing S B.K + B.regular.pairing S S = -2
  span : SectionFibreSpan B S P

variable [Z.Over (Spec (.of k))] [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
  [IsProper (Z ↘ Spec (.of k))] {s : ConductorData k Z R.p}
  [IsAlgClosed k] [CharP k R.p] (r : Resolved s μ R.H) (large : 13 ≤ R.p)
  (tower : SectionTower μ t R S P)

include r large tower

theorem baseOfSetup : BaseInputs t R S P := by
  obtain ⟨i, hi, eq⟩ := tower.chosen
  obtain ⟨j, single, one, _⟩ := rulingOfSetup r tower.canonical tower.fibre large
  rw [single, Finset.mem_singleton] at hi
  subst j
  have cl := ((mem_horizontals i).mp (show i ∈ horizontals μ R by simp [single])).1
  have big := r.big (by omega)
  have nef := nefOfPullback r.rep s.ample
  refine ⟨tower.canonical, tower.sectionPull, tower.fibrePull, spanDivisors tower.span _,
    tower.adjunction, nef, big, ?_, fibrePositive tower.fibre tower.canonical nef big,
    ?_, ?_, tower.fibre, ?_, ?_⟩
  · rw [tower.canonical]
    exact r.anticanonical (by omega)
  · rw [← t.totalPair, ← tower.sectionPull, eq, primeDiv, pairing_single, one_mul, one_mul]
    exact Exceptional.self_negative A.regular (σ := μ) ⟨i, cl⟩ (Z ↘ Spec (.of k)) s.cart
  · rw [eq]
    exact (Exceptional.contracted (σ := μ) ⟨i, cl⟩).zero r.rep
  · rw [eq, fiberDegree_prime, one, Nat.cast_one]
  · rw [← R.fibrePair tower.fibre, fibreSquare tower.fibre]

theorem localOfSetup : LocalFibres t R := by
  obtain ⟨δ, _⟩ := discrepancyOfSetup r (by omega)
  obtain ⟨i, _, eq⟩ := tower.chosen
  have g := baseOfSetup r large tower
  exact localFibres g tower.span (contractedOfDiscrepancy δ r.rep large r.over s.pic s.cart
    g (rankOneOfSetup r (by omega) tower.canonical tower.fibre) ⟨i, eq⟩
    (positiveOffExceptional r.rep s.ample) tower.span r.minimal)

/-- The exclusion uses no separate numerical rank-one, discrepancy or positivity inputs. -/
theorem excludedOfSetup {n : ℕ}
    (lattice : (assembled (baseOfSetup r large tower) (localOfSetup r large tower)).Lattice n)
    (double : (assembled (baseOfSetup r large tower) (localOfSetup r large tower)).CoverGeometry) :
    False := by
  obtain ⟨δ, _⟩ := discrepancyOfSetup r (by omega)
  obtain ⟨i, _, eq⟩ := tower.chosen
  exact excludedOfRulingLemma δ r.rep large r.over s.pic s.cart (baseOfSetup r large tower)
    (rankOneOfSetup r (by omega) tower.canonical tower.fibre) ⟨i, eq⟩
    (positiveOffExceptional r.rep s.ample) tower.span r.minimal lattice double

end Surfaces.Geonormal.PointSequence
