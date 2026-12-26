/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.RankCount
public import Surfaces.Eff.FamilyDegree
import all Surfaces.Red.Intersection.CartierPairing

/-! # From Picard number one to the rank count in Proposition 7.5 -/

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

private theorem relation {N : Type*} [AddCommGroup N] (rank : Module.rank ℤ N = 1)
    (x y : N) : ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y = 0 := by
  by_contra! h
  have li : LinearIndependent ℤ ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    have zero : g 0 = 0 ∧ g 1 = 0 := by
      by_contra! bad
      exact h (g 0) (g 1) (or_iff_not_imp_left.mpr fun e ↦ bad (not_not.mp e)) hg
    fin_cases i
    · exact zero.1
    · exact zero.2
  have le := li.cardinal_lift_le_rank
  rw [rank] at le
  norm_num at le

variable {Z : Scheme.{u}} {μ : A.X ⟶ Z} {q : Z ⟶ Spec (.of k)}
  (over : μ ≫ q = A.X ↘ Spec (.of k))

include over in
/-- Algebraically trivial classes on a possibly singular target pull back to
numerically trivial divisors on the regular surface. -/
theorem algebraicPullbackZero {L : Additive (LineBundleClass Z)} (alg : L ∈ algebraic q)
    (rep : A.regular.line D = pullback μ L.toMul) : A.regular.pairing D = 0 := by
  ext i
  let _ := curveOver k i
  have := A.regular.prime_curve i
  let j := (prime i).subschemeι
  have eq : (j ≫ μ) ≫ q = (prime i).subscheme ↘ Spec (.of k) := by
    rw [Category.assoc, over]
    rfl
  have w : j ≫ A.X ↘ Spec (.of k) =
      ((prime i).subscheme ↘ Spec (.of k)) ≫ Spec.algebraMap k k := by
    change _ = _ ≫ Spec.map (𝟙 (CommRingCat.of k))
    rw [Spec.map_id, Category.comp_id]
    rfl
  have zero := Family.degree_zero (j ≫ μ) eq A.regular j w (two_affines i A.regular) alg
  change A.regular.pairing D (Finsupp.single i 1) = 0
  rw [pairing_comm, A.regular.pairing_eq_degree, rep, intersectionNumber_def, pullback_comp]
  exact zero

variable {M : LineBundleClass Z} (rep : A.regular.line R.H = pullback μ M)
  (pic : Module.rank ℤ (NeronSeveri q) = 1)

include over rep pic in
/-- Picard number one suffices, even when the Néron–Severi group has torsion. -/
theorem pullbackRankOneOfPicardNumber (big : 0 < A.regular.pairing R.H R.H) :
    PullbackRankOne μ R := by
  intro L V hV
  let π := (algebraic q).mkQ
  obtain ⟨a, b, nonzero, rel⟩ :=
    relation pic (π (Additive.ofMul L)) (π (Additive.ofMul M))
  have alg : a • Additive.ofMul L + b • Additive.ofMul M ∈ algebraic q := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change π _ = 0
    rw [map_add, map_smul, map_smul]
    exact rel
  have line : A.regular.line (a • V + b • R.H) =
      pullback μ (a • Additive.ofMul L + b • Additive.ofMul M).toMul := by
    change _ = pullback μ (L ^ a * M ^ b)
    rw [A.regular.line_add, line_zsmul, line_zsmul, hV, rep, pullback_mul,
      pullback_zpow, pullback_zpow]
  have zero := algebraicPullbackZero over alg line
  have eq (W) : a * A.regular.pairing V W + b * A.regular.pairing R.H W = 0 := by
    have h := LinearMap.congr_fun zero W
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, LinearMap.zero_apply] using h
  have ne : a ≠ 0 := by
    intro e
    have h := eq R.H
    rw [e, zero_mul, zero_add] at h
    exact (mul_ne_zero (nonzero.resolve_left (not_not.mpr e)) big.ne') h
  exact ⟨a, -b, ne, fun W ↦ by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left (eq W)⟩

variable [IsAlgClosed k] [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
  [IsModification μ] [LocallyOfFiniteType q] (cart : Exceptional.CartierMultiples Z)
  (g : BaseInputs t R S P) (span : SectionFibreSpan B S P)
  (sectionOnly : ∀ i : CodimensionOnePoint A.X, IsClosed {μ (i : A.X)} →
    ¬ IsClosed {R.ruling.g (i : A.X)} → R.A = Finsupp.single i 1)

include over rep pic cart g span sectionOnly

theorem rankEqualityOfPicardNumber : (verticalPrimes μ R).card = t.transforms.length :=
  rankEquality q cart (pullbackRankOneOfPicardNumber over rep pic g.big) g rep span sectionOnly

variable (minimal : A.NoExceptionalFirstKind μ)
include minimal

theorem contractedOfPicardNumber : ContractedComponents t R :=
  contractedOfPicard q cart (pullbackRankOneOfPicardNumber over rep pic g.big)
    g rep span sectionOnly minimal

/-- Proposition 7.5 with Picard number measured on the target of the resolution. -/
theorem excludedOfPicardNumber (rank : R.RankOne) (cases : Alternatives R.data) {n : ℕ}
    (lattice : (assembled g (localFibres g span
      (contractedOfPicardNumber over rep pic cart g span sectionOnly minimal))).Lattice n)
    (double : (assembled g (localFibres g span
      (contractedOfPicardNumber over rep pic cart g span sectionOnly minimal))).CoverGeometry) :
    False :=
  excludedOfPicard q cart (pullbackRankOneOfPicardNumber over rep pic g.big)
    g rep span sectionOnly minimal rank cases lattice double

end Surfaces.Geonormal.PointSequence
