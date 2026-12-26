/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.RulingAlternatives
public import Surfaces.Red.Models.Local.ContractionCriterion
public import Surfaces.Eff.BoundaryResolution

/-! # Exceptional divisors on the minimal resolution in Lemma 7.3 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface Surfaces.Red.Modification
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A : Model k} {Z : Scheme.{u}}

/-- Resolve the target and lift the anticanonical boundary. Minimality supplies both
the canonical degree inequalities and the exclusion of exceptional curves of the first kind. -/
theorem resolutionOfSetup [Z.Over (Spec (.of k))] [IsNormalScheme Z] [IsIntegral Z]
    [IsNoetherian Z] [IsProper (Z ↘ Spec (.of k))] {p : ℕ} {D : SchemeWeilDivisor Z}
    (theory : ResolutionTheory k) (dim : topologicalKrullDim Z = 2)
    (M : LineBundleClass Z) (amp : M.IsAmple)
    (constants : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k Z))
    (boundary : BoundaryFormula k p 1 D) :
    ∃ (B : Model k) (μ : B.X ⟶ Z) (_ : IsModification μ) (H E : SchemeWeilDivisor B.X),
      μ ≫ Z ↘ Spec (.of k) = B.X ↘ Spec (.of k) ∧ B.NoExceptionalFirstKind μ ∧
      B.regular.line H = pullback μ M ∧
      CanonicalCycle B.regular μ p B.K (strict μ D) E 1 := by
  obtain ⟨T, ω, K, E, min, can, hK, cycle⟩ :=
    boundary.resolve theory dim ⟨M, amp⟩ constants numTrivial_one
  let B : Model k := ⟨T.Y, T.over, T.regular, K, T.regular.serreTheory can hK⟩
  obtain ⟨H, hH⟩ := T.regular.line_surjective (pullback T.σ M)
  refine ⟨B, T.σ, T.modification, H, E, T.comm, fun i ↦ min.no_first_kind i.val i.property,
    hH, ?_⟩
  simpa only [pullback_one] using cycle

variable {μ : A.X ⟶ Z} [IsModification μ] {L : LineBundleClass Z}
  {H U : SchemeWeilDivisor A.X} (rep : A.regular.line H = pullback μ L)

include rep in
theorem discrepancyOrthogonal (supp : Exceptional.Supported μ U) :
    A.regular.pairing U H = 0 :=
  pair_exceptional A.regular supp rep

include rep in
theorem positiveOffExceptional (amp : L.IsAmple) (i : CodimensionOnePoint A.X)
    (out : ¬ IsClosed {μ (i : A.X)}) : 0 < row A.regular i H := by
  let _ := curveOver k i
  have := A.regular.prime_curve i
  let f := (prime i).subschemeι ≫ μ
  have : IsFinite f := Curve.finite_of_not_closed k f (by
    simpa only [f, Scheme.Hom.comp_apply, prime,
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton] using out)
  rw [row, A.regular.pairing_eq_degree, rep, intersectionNumber_pullback]
  exact Ample.positive f k amp

include rep in
theorem nefOfPullback (amp : L.IsAmple) (i : CodimensionOnePoint A.X) :
    0 ≤ row A.regular i H := by
  by_cases cl : IsClosed {μ (i : A.X)}
  · exact ((Exceptional.contracted (σ := μ) ⟨i, cl⟩).zero rep).ge
  exact (positiveOffExceptional rep amp i cl).le

variable [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
  (q : Z ⟶ Spec (.of k)) [LocallyOfFiniteType q] (cart : Exceptional.CartierMultiples Z)

include q in
theorem supportedOfStrictZero (miss : ∀ j, U (strictPrime μ j) = 0) :
    Exceptional.Supported μ U := by
  intro i hi
  apply closed_of_not_strict μ q A.regular.dimension
  rintro ⟨j, rfl⟩
  exact Finsupp.mem_support_iff.mp hi (miss j)

open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor in
include cart in
omit [IsNormalScheme Z] in
theorem cartierMultiple (D : SchemeWeilDivisor Z) :
    ∃ (d : ℤ) (Q : Scheme.CartierDivisor Z), 0 < d ∧ Q.toWeilDivisor = d • D := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨1, 0, by decide, by rw [← toWeilDivisorHom_apply, map_zero, smul_zero]⟩
  | add D E hd he =>
    obtain ⟨d, P, hp, ep⟩ := hd
    obtain ⟨e, Q, hq, eq⟩ := he
    refine ⟨d * e, e • P + d • Q, mul_pos hp hq, ?_⟩
    rw [← toWeilDivisorHom_apply, map_add, map_zsmul, map_zsmul, toWeilDivisorHom_apply,
      toWeilDivisorHom_apply, ep, eq, smul_smul, smul_smul, mul_comm e d, smul_add]
  | single i a =>
    obtain ⟨n, Q, hn, eq⟩ := cart i
    refine ⟨n, a • Q, by exact_mod_cast hn, ?_⟩
    rw [← toWeilDivisorHom_apply, map_zsmul, toWeilDivisorHom_apply, eq,
      ← Nat.cast_smul_eq_nsmul ℤ, smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]

include q in
/-- A pullback has the target's prescribed coefficients away from exceptional curves. -/
theorem liftCartier (μ : A.X ⟶ Z) [IsModification μ] (Q : Scheme.CartierDivisor Z) :
    ∃ E, Exceptional.Supported μ E ∧
      A.regular.line (strict μ Q.toWeilDivisor + E) = pullback μ Q.toLineBundleClass := by
  have := A.regular.proper
  have := A.regular.regularScheme
  have := isNoetherian_of_finiteType (A.X ↘ Spec (.of k))
  obtain ⟨E, miss, line⟩ := exceptional_part μ A.regular Q
  exact ⟨E, supportedOfStrictZero q miss, line⟩

variable {Q : Scheme.CartierDivisor Z} {C D : SchemeWeilDivisor Z} {p : ℕ}
  (line : A.regular.line H = pullback μ Q.toLineBundleClass)
  (mult : Q.toWeilDivisor = (2 * (p : ℤ)) • C)

include q line mult in
theorem polarizationSquare :
    A.regular.pairing H H = 2 * (p : ℤ) * A.regular.pairing (strict μ C) H := by
  obtain ⟨E, supp, lift⟩ := liftCartier (A := A) q μ Q
  have eq := A.regular.pairing_congr (line.trans lift.symm) H
  rw [mult, map_smul, map_add, LinearMap.add_apply, discrepancyOrthogonal line supp,
    add_zero, map_smul, LinearMap.smul_apply, smul_eq_mul] at eq
  exact eq

include q line mult in
theorem polarizationBig (amp : Q.toLineBundleClass.IsAmple) (eff : 0 ≤ C) (ne : C ≠ 0)
    (hp : 0 < p) : 0 < A.regular.pairing H H := by
  rw [polarizationSquare q line mult]
  refine mul_pos (by positivity) ?_
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr ne
  let i := strictPrime μ j
  have out : ¬ IsClosed {μ (i : A.X)} :=
    fun cl ↦ Exceptional.outside A.regular q (σ := μ) ⟨i, cl⟩ ⟨j, rfl⟩
  have mem : i ∈ (strict μ C).support := by
    rw [Finsupp.mem_support_iff, strict_coeff]
    exact Finsupp.mem_support_iff.mp hj
  rw [expand_left]
  refine Finset.sum_pos' (fun a _ ↦ mul_nonneg (strict_effective μ eff a)
    (nefOfPullback line amp a)) ⟨i, mem, ?_⟩
  exact mul_pos (lt_of_le_of_ne (strict_effective μ eff i) (Finsupp.mem_support_iff.mp mem).symm)
    (positiveOffExceptional line amp i out)

end Surfaces.Geonormal.PointSequence
