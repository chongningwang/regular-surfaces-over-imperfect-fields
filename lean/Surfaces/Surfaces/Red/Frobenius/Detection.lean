/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Detection of geometric non-reducedness by one extension of exponent one

The coefficients of a linear dependence among p-th powers acquire roots over K.
Reducedness over K therefore makes the p-th powers of any k-basis independent.
This independence persists over every extension L. No finiteness of the p-basis
or of the algebra is needed.
-/

public section

open scoped TensorProduct

namespace Surfaces.Red.Frobenius

variable {k K A : Type*} [Field k] [Field K] [CommRing A] [Algebra k K] [Algebra k A]
  {p : ℕ} [ExpChar k p]

theorem independent_pow (roots : ∀ c : k, ∃ t : K, t ^ p = algebraMap k K c)
    (red : IsReduced (K ⊗[k] A)) {ι : Type*} {v : ι → A} (hv : LinearIndependent k v) :
    LinearIndependent k (fun i ↦ v i ^ p) := by
  classical
  choose r hr using roots
  have lin : LinearIndependent K (fun i ↦ (1 : K) ⊗ₜ[k] v i) :=
    Module.Flat.linearIndependent_one_tmul hv
  refine linearIndependent_iff'.mpr ?_
  intro s g hs i hi
  have hz : ∑ j ∈ s, r (g j) • ((1 : K) ⊗ₜ[k] v j) = 0 := by
    rcases subsingleton_or_nontrivial (K ⊗[k] A) with _ | _
    · exact Subsingleton.elim _ _
    have := expChar_of_injective_algebraMap (algebraMap k (K ⊗[k] A)).injective p
    apply IsReduced.eq_zero
    refine ⟨p, ?_⟩
    rw [sum_pow_char]
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Algebra.TensorProduct.tmul_pow, hr]
    have eq (j) : algebraMap k K (g j) ⊗ₜ[k] (v j ^ p) = (1 : K) ⊗ₜ[k] (g j • v j ^ p) := by
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    simp_rw [eq]
    rw [← TensorProduct.tmul_sum, hs, TensorProduct.tmul_zero]
  have h := linearIndependent_iff'.mp lin s (fun j ↦ r (g j)) hz i hi
  have e := hr (g i)
  rw [h, zero_pow (expChar_pos k p).ne'] at e
  exact (algebraMap k K).injective (e.symm.trans (map_zero _).symm)

/-- The affine criterion for a single extension containing all p-th roots. -/
theorem reduced_extension (hp : 1 < p)
    (roots : ∀ c : k, ∃ t : K, t ^ p = algebraMap k K c)
    (red : IsReduced (K ⊗[k] A)) (L : Type*) [Field L] [Algebra k L] :
    IsReduced (L ⊗[k] A) := by
  classical
  rw [isReduced_iff_pow_one_lt p hp]
  intro x hx
  rcases subsingleton_or_nontrivial (L ⊗[k] A) with _ | _
  · exact Subsingleton.elim _ _
  have := expChar_of_injective_algebraMap (algebraMap k (L ⊗[k] A)).injective p
  let b := Module.Free.chooseBasis k A
  let c := (b.baseChange L).repr x
  have eq : ∑ i ∈ c.support, c i ⊗ₜ[k] b i = x := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Module.Basis.baseChange_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
      (b.baseChange L).linearCombination_repr x
  have lin : LinearIndependent L (fun i ↦ (1 : L) ⊗ₜ[k] (b i ^ p)) :=
    Module.Flat.linearIndependent_one_tmul (independent_pow roots red b.linearIndependent)
  have hz : ∑ i ∈ c.support, (c i ^ p) • ((1 : L) ⊗ₜ[k] (b i ^ p)) = 0 := by
    rw [← eq, sum_pow_char] at hx
    simpa only [Algebra.TensorProduct.tmul_pow, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one] using hx
  rw [← eq]
  apply Finset.sum_eq_zero
  intro i hi
  have h := linearIndependent_iff'.mp lin c.support (fun j ↦ c j ^ p) hz i hi
  rw [show c i = 0 from eq_zero_of_pow_eq_zero h, TensorProduct.zero_tmul]

end Surfaces.Red.Frobenius
