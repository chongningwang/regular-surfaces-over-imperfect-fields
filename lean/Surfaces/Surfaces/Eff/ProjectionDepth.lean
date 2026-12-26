/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ProjectionDualRank
public import TauCeti.RingTheory.IntegralClosure.Reflexive
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
public import TauCeti.RingTheory.RegularLocalRing.DimensionTwo

/-! # Depth of the finite algebra dual over the source ring -/

public section

open Pointwise Module Surfaces.Eff.Coextension

namespace Surfaces.Eff.CanonicalExistence

universe u

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [IsDomain A] [IsDomain B] [IsNoetherianRing A] [Module.Finite A B]

omit [IsNoetherianRing A] in
theorem source_torsionFree (M : Type u) [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] [IsTorsionFree A M] : IsTorsionFree B M := by
  rw [isTorsionFree_iff_smul_eq_zero]
  intro b m eq
  by_cases hb : b = 0
  · exact Or.inl hb
  right
  have ne := Ideal.IsIntegral.under_ne_bot A (Ideal.span_singleton_eq_bot.not.mpr hb)
  obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (show algebraMap A B x ∈ Ideal.span {b} from hx)
  have e : x • m = 0 := by rw [← IsScalarTower.algebraMap_smul B, ← hy, mul_smul, eq, smul_zero]
  exact (smul_eq_zero.mp e).resolve_left nx

variable [IsNoetherianRing B]

omit [IsDomain B] [Module.Finite A B] in
/-- A depth bound of two at the contracted prime passes up a finite extension.
After dividing by a regular element, use contraction of associated primes. -/
theorem source_depth (M : Type u) [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] [IsTorsionFree A M] [Module.Finite A M] [Module.Finite B M]
    (q : Ideal B) [q.IsPrime] (hp : (q.under A).height > 1)
    (d : 2 ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime (q.under A))
      (LocalizedModule (q.under A).primeCompl M))) :
    2 ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q)
      (LocalizedModule q.primeCompl M)) := by
  have ne : q.under A ≠ ⊥ := by
    intro e
    simp [e] at hp
  obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have reg : IsSMulRegular M x := fun _ _ e ↦ smul_right_injective M nx e
  let y := algebraMap A B x
  have regB : IsSMulRegular M y := fun a b hab ↦ reg (by simpa [y] using hab)
  have eq : x • (⊤ : Submodule A M) = (y • (⊤ : Submodule B M)).restrictScalars A := by
    ext z
    simp [y, Submodule.mem_smul_pointwise_iff_exists]
  let e : QuotSMulTop x M ≃ₗ[A] QuotSMulTop y M :=
    Submodule.quotEquivOfEq _ _ eq ≪≫ₗ Submodule.Quotient.restrictScalarsEquiv A _
  rw [← TauCeti.depth_localizedModule_quotSMulTop_add_one regB q hx]
  rw [← one_add_one_eq_two, ENat.add_le_add_iff_right ENat.one_ne_top]
  apply TauCeti.one_le_depth_localizedModule_iff.mpr
  intro ass
  have a := (e.isAssociatedPrime_iff (I := q.under A)).mpr (IsAssociatedPrime.comap ass)
  rw [← TauCeti.depth_localizedModule_quotSMulTop_add_one reg _ hx,
    TauCeti.depth_localizedModule_eq_zero_iff.mpr a, zero_add] at d
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) d

variable [IsIntegrallyClosed A] [IsIntegrallyClosed B]

omit [IsNoetherianRing B] [IsIntegrallyClosed B] in
private theorem normal_depth (p : Ideal A) [p.IsPrime] (hp : 1 < p.height) :
    2 ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) := by
  have : IsIntegrallyClosed (Localization.AtPrime p) :=
    isIntegrallyClosed_of_isLocalization _ p.primeCompl p.primeCompl_le_nonZeroDivisors
  apply IsLocalRing.two_le_depth_of_isIntegrallyClosed
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
  exact WithBot.coe_le_coe.mpr (not_lt.mp fun h ↦ hp.not_ge (ENat.lt_two_iff.mp h))

attribute [local instance low] action tower

/-- The finite algebra dual is reflexive over the larger normal domain. -/
theorem source_reflexive : IsReflexive B (B →ₗ[A] A) := by
  let M := B →ₗ[A] A
  have : Module.Finite B M := Module.Finite.of_restrictScalars_finite A B M
  have : IsTorsionFree B M := source_torsionFree A B M
  constructor
  apply LinearMap.bijective_of_depth_of_addCommGroup
  intro q _
  by_cases small : q.height ≤ 1
  · exact Or.inl (q.bijective_localizedModule_map_dual_eval_of_height_le_one small)
  right
  have high := lt_of_not_ge small
  have hp := high.trans_le (Ideal.height_le_height_under_of_isIntegral (R := A) q)
  refine ⟨source_depth A B M q hp ?_, ?_⟩
  · exact Ideal.le_depth_localizedModule_dual (M := B) _ (n := 2) le_rfl
      (normal_depth A _ hp)
  apply TauCeti.one_le_depth_localizedModule_iff.mp
  exact one_le_two.trans (Ideal.le_depth_localizedModule_dual
    (M := Dual B M) q (n := 2) le_rfl (normal_depth B q high))

omit [IsIntegrallyClosed B] [IsDomain B] [IsNoetherianRing B] in
theorem projective_of_reflexive [IsRegularRing B] (dim : ringKrullDim B ≤ 2)
    (M : Type u) [AddCommGroup M] [Module B M] [Module.Finite B M] [IsReflexive B M] :
    Module.Projective B M := by
  have := Module.finitePresentation_of_finite B M
  have := Module.finitePresentation_of_finite B (Dual B M)
  apply Module.projective_of_localization_maximal
  intro q _
  let R := Localization.AtPrime q
  let f := LocalizedModule.mkLinearMap q.primeCompl M
  have small : ringKrullDim R ≤ 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q]
    exact q.height_le_ringKrullDim_of_isPrime.trans dim
  have : IsReflexive R (LocalizedModule q.primeCompl M) := by
    constructor
    apply (LocalizedModule.bijective_map_dual_eval_iff q.primeCompl R f).mp
    exact (IsLocalizedModule.mapEquiv q.primeCompl f
      (LocalizedModule.mkLinearMap q.primeCompl (Dual B (Dual B M))) R (evalEquiv B M)).bijective
  have := TauCeti.IsRegularLocalRing.free_of_isReflexive small (LocalizedModule q.primeCompl M)
  infer_instance

omit [IsNoetherianRing B] in
theorem source_dualLine [FaithfulSMul A B] [IsRegularRing B] (dim : ringKrullDim B ≤ 2) :
    DualLine A B (algebraMap A B) := by
  have := Module.Finite.of_restrictScalars_finite A B (B →ₗ[A] A)
  have := source_reflexive A B
  exact (dualLine_iff_projective A B).mpr (projective_of_reflexive B dim _)

end Surfaces.Eff.CanonicalExistence
