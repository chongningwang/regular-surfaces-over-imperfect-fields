/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.TraceForm

/-! # A rational functional is integral outside finitely many primes -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter

namespace Surfaces.Red.Canonical

universe u

variable {X Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] [IsNormalScheme Y]
  {E : Type u} [Field E] [Algebra E Y.functionField] {p : ℕ}

theorem almost_regular (z : Y.functionField) :
    ∀ᶠ t : CodimensionOnePoint Y in cofinite, z ∈ localRing t := by
  by_cases hz : z = 0
  · exact Eventually.of_forall fun _ ↦ hz.symm ▸ zero_mem _
  let u := Additive.ofMul (Units.mk0 _ hz)
  refine eventually_cofinite.mpr ((SchemeWeilDivisor.finite_support_orderAt u).subset ?_)
  intro t bad zero
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  apply bad
  change SchemeWeilDivisor.orderAt t u = 0 at zero
  rw [SchemeWeilDivisor.orderAt_apply] at zero
  exact Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg
    (show Y.ord z (t : Y) = 0 from zero).ge

omit [IsNormalScheme Y] [AlgebraicGeometry.IsNoetherian Y] in
theorem integral_on_chart (hp : 0 < p) (ht : Frobenius.HeightOne p (algebraMap E Y.functionField))
    (φ : Y.functionField →ₗ[E] E) (t : CodimensionOnePoint Y)
    {V : Y.Opens} [Nonempty V] (aff : IsAffineOpen V) (hx : (t : Y) ∈ V)
    (reg : ∀ a : Γ(Y, V), algebraMap E Y.functionField (φ (Y.germToFunctionField V a)) ∈
      localRing t) : IntegralDual (localRing t) φ := by
  let x : V := ⟨t, hx⟩
  let _ := Y.presheaf.algebra_section_stalk x
  have := aff.isLocalization_stalk x
  let S := (aff.primeIdealOf x).asIdeal.primeCompl
  rintro _ ⟨z, rfl⟩
  obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj S z
  have unit := IsLocalization.map_units (Y.presheaf.stalk (t : Y)) (show S from b)
  let r := (Y.presheaf.germ V (t : Y) hx).hom
  let j := algebraMap (Y.presheaf.stalk (t : Y)) Y.functionField
  change z * r b.val = r a at hz
  change IsUnit (r b.val) at unit
  obtain ⟨d, hd⟩ := unit.exists_right_inv
  obtain ⟨e, he⟩ := ht (j d)
  have eq : j z = e • Y.germToFunctionField V (a * b.val ^ (p - 1)) := by
    rw [Algebra.smul_def, he, ← Y.algebraMap_germ_eq_germToFunctionField hx]
    change j z = j d ^ p * j (r (a * b.val ^ (p - 1)))
    rw [← map_pow, ← map_mul, map_mul r, map_pow r, ← hz, mul_assoc z, ← pow_succ',
      Nat.sub_add_cancel hp, mul_left_comm, ← mul_pow, mul_comm d, hd, one_pow, mul_one]
  change algebraMap E Y.functionField (φ (j z)) ∈ localRing t
  rw [eq, map_smul, smul_eq_mul, map_mul, he]
  exact (localRing t).mul_mem ((localRing t).pow_mem ⟨d, rfl⟩ p) (reg _)

variable [IsIntegral X]

theorem almost_integral (f : Y ⟶ X) [IsDominant f] [IsFinite f] (hp : 0 < p) :
    let _ := f.functionFieldMap.hom.toAlgebra
    Frobenius.HeightOne p (algebraMap X.functionField Y.functionField) →
    ∀ φ : Y.functionField →ₗ[X.functionField] X.functionField,
      ∀ᶠ t : CodimensionOnePoint Y in cofinite, IntegralDual (localRing t) φ := by
  intro alg ht φ
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f (genericPoint Y))) isOpen_univ
  replace hU : IsAffineOpen U := hU
  let V := f ⁻¹ᵁ U
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have : Nonempty V := ⟨⟨genericPoint Y, hx⟩⟩
  let _ := (f.app U).hom.toAlgebra
  have : Module.Finite Γ(X, U) Γ(Y, V) := f.finite_app U hU
  obtain ⟨n, s, sp⟩ := Module.Finite.exists_fin (R := Γ(X, U)) (M := Γ(Y, V))
  let j := algebraMap X.functionField Y.functionField
  let r := (Y.germToFunctionField V).hom
  have ev : ∀ᶠ t : CodimensionOnePoint Y in cofinite, (t : Y) ∈ V :=
    eventually_cofinite.mpr (CodimensionOnePoint.finite_setOfPred_notMem V)
  have gen : ∀ᶠ t : CodimensionOnePoint Y in cofinite, ∀ i, j (φ (r (s i))) ∈ localRing t :=
    eventually_all.mpr fun i ↦ almost_regular _
  filter_upwards [ev, gen] with t mem reg
  apply integral_on_chart hp ht φ t (hU.preimage f) mem
  intro z
  change j (φ (r z)) ∈ localRing t
  have hz : z ∈ Submodule.span Γ(X, U) (Set.range s) := by rw [sp]; trivial
  induction hz using Submodule.span_induction with
  | zero => simp
  | mem z h => obtain ⟨i, rfl⟩ := h; exact reg i
  | add a b _ _ ha hb => rw [map_add, map_add, map_add]; exact add_mem ha hb
  | smul a z _ h =>
    let c := X.germToFunctionField U a
    have eq : j c = r ((f.app U).hom a) := DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (f.germToFunctionField_functionFieldMap U)) a
    have e : r (a • z) = c • r z := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      exact congrArg (· * r z) eq.symm
    rw [e, map_smul, smul_eq_mul, map_mul, eq]
    exact (localRing t).mul_mem ⟨_, Y.algebraMap_germ_eq_germToFunctionField mem _⟩ h

end Surfaces.Red.Canonical
