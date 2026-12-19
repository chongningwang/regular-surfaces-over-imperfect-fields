/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Boundary

/-! # Intersection with the generic fiber of a map to a curve

Use the degree of the extension of function fields for a horizontal
prime and zero for a vertical prime. This is compatible with both the
projection formula over the ground field and norm descent.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface
noncomputable section

variable {X B T : Scheme.{u}} [IsIntegral B]

@[expose] def horizontalDegree [IsIntegral T] (σ : T ⟶ B) : ℕ := by
  classical
  exact if h : IsDominant σ then Module.finrank σ.functionFieldMap.hom.fieldRange T.functionField
    else 0

theorem horizontal_dominant [IsIntegral T] {σ : T ⟶ B} (hd : 0 < horizontalDegree σ) :
    IsDominant σ := by
  by_contra bad
  simp [horizontalDegree, bad] at hd

theorem horizontal_eq [IsIntegral T] (σ : T ⟶ B) [h : IsDominant σ] :
    horizontalDegree σ =
      Module.finrank σ.functionFieldMap.hom.fieldRange T.functionField := by
  simp [horizontalDegree, h]

theorem horizontal_norm [IsIntegral T] [IsNormalScheme B] (σ : T ⟶ B)
    [IsDominant σ] [UniversallyClosed σ] {L : LineBundleClass B} {n : ℕ}
    (eq : pullback σ L ^ n = 1) : L ^ (n * horizontalDegree σ) = 1 := by
  let _ := σ.functionFieldMap.hom.toAlgebra
  have deg : Module.finrank B.functionField T.functionField = horizontalDegree σ := by
    rw [horizontal_eq]
    exact Algebra.finrank_eq_of_equiv_equiv σ.functionFieldMap.hom.rangeRestrictFieldEquiv
      (RingEquiv.refl _) rfl
  rw [pow_mul, ← deg]
  exact norm_descent σ (by rw [pullback_pow, eq])

variable (g : X ⟶ B)

abbrev onPrime (i : CodimensionOnePoint X) := (prime i).subschemeι ≫ g

def fiberDegree : SchemeWeilDivisor X →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun i ↦ (horizontalDegree (onPrime g i) : ℤ))

theorem fiberDegree_sum (D : SchemeWeilDivisor X) :
    fiberDegree g D = ∑ i ∈ D.support, D i * horizontalDegree (onPrime g i) := by
  simp only [fiberDegree, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]

theorem fiberDegree_prime (i : CodimensionOnePoint X) :
    fiberDegree g (primeDiv i) = horizontalDegree (onPrime g i) := by
  rw [fiberDegree, Finsupp.linearCombination_single, one_smul]

theorem fiberDegree_vertical {D : SchemeWeilDivisor X}
    (vertical : ∀ i ∈ D.support, ¬ IsDominant (onPrime g i)) : fiberDegree g D = 0 := by
  rw [fiberDegree_sum]
  exact Finset.sum_eq_zero fun i hi ↦ by simp [horizontalDegree, vertical i hi]

theorem fiberDegree_nonneg {D : SchemeWeilDivisor X} (eff : ∀ i, 0 ≤ D i) :
    0 ≤ fiberDegree g D := by
  rw [fiberDegree_sum]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (eff i) (Int.natCast_nonneg _)

theorem horizontal_prime {D : SchemeWeilDivisor X} (eff : ∀ i, 0 ≤ D i)
    (pos : 0 < fiberDegree g D) :
    ∃ (i : CodimensionOnePoint X) (m : ℕ), D i = m ∧ 0 < m ∧
      0 < horizontalDegree (onPrime g i) ∧
      (m : ℤ) * horizontalDegree (onPrime g i) ≤ fiberDegree g D := by
  rw [fiberDegree_sum] at pos ⊢
  have ex : ∃ i ∈ D.support, 0 < D i * (horizontalDegree (onPrime g i) : ℤ) := by
    by_contra! le
    exact pos.not_ge (Finset.sum_nonpos le)
  obtain ⟨i, hi, nz⟩ := ex
  have hd : 0 < horizontalDegree (onPrime g i) := by
    by_contra! le
    rw [Nat.eq_zero_of_le_zero le, Nat.cast_zero, mul_zero] at nz
    exact lt_irrefl _ nz
  refine ⟨i, (D i).toNat, (Int.toNat_of_nonneg (eff i)).symm, ?_, hd, ?_⟩
  · have := (eff i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm
    omega
  · rw [Int.toNat_of_nonneg (eff i)]
    exact Finset.single_le_sum (f := fun j ↦ D j * horizontalDegree (onPrime g j))
      (fun j _ ↦ mul_nonneg (eff j) (Int.natCast_nonneg _)) hi

end

end Surfaces.Eff
