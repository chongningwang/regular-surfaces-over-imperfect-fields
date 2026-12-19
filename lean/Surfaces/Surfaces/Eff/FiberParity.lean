/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.VerticalTwist

/-! # Adjunction with the residue degree retained

For a cycle on a closed fiber, each contribution to twice the arithmetic
genus formula is divisible by twice the degree of the base point. This
includes singular curves and signed cycles.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K D : SchemeWeilDivisor X} {d : ℤ}

theorem adjunction_parity (th : h.SerreTheory K)
    (div : ∀ i ∈ D.support, d ∣ weight k i ∧ d ∣ (curveGenus k i : ℤ)) :
    2 * d ∣ h.pairing D (K + D) := by
  classical
  induction D using Finsupp.induction with
  | zero => simp
  | single_add i n A out nz ih =>
    have mem : i ∈ (Finsupp.single i n + A).support := by
      simpa [Finsupp.mem_support_iff, Finsupp.notMem_support_iff.mp out] using nz
    have small : A.support ⊆ (Finsupp.single i n + A).support := by
      intro j hj
      have ne : j ≠ i := fun e ↦ out (e ▸ hj)
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne ne, zero_add]
      exact Finsupp.mem_support_iff.mp hj
    obtain ⟨dw, dg⟩ := div i mem
    have one : 2 * d ∣ row h i K + h.entry i i := by
      rw [th.adjunction, ← mul_sub]
      exact mul_dvd_mul_left _ (dvd_sub dg dw)
    have two : 2 * d ∣ n * (n - 1) * h.entry i i := by
      rw [← row_prime h]
      exact mul_dvd_mul (Int.even_mul_pred_self n).two_dvd (dw.trans (row_dvd h _ _))
    have cross : 2 * d ∣ 2 * row h i A := mul_dvd_mul_left _ (dw.trans (row_dvd h _ _))
    have eq : Finsupp.single i n = n • primeDiv i := by
      rw [primeDiv, Finsupp.smul_single, smul_eq_mul, mul_one]
    have calcEq : h.pairing (n • primeDiv i + A) (K + (n • primeDiv i + A)) =
        h.pairing A (K + A) + n * (row h i K + h.entry i i) +
        n * (n - 1) * h.entry i i + n * (2 * row h i A) := by
      rw [map_add h.pairing, LinearMap.add_apply, map_zsmul h.pairing, LinearMap.smul_apply,
        smul_eq_mul]
      change n * row h i _ + _ = _
      simp only [map_add, map_zsmul, smul_eq_mul, row_prime, h.pairing_comm A (primeDiv i)]
      change n * _ + (_ + (n * row h i A + _)) = _
      ring
    rw [eq, calcEq]
    exact dvd_add (dvd_add (dvd_add (ih fun t ht ↦ div t (small ht)) (one.mul_left n)) two)
      (cross.mul_left n)

theorem canonical_parity (th : h.SerreTheory K)
    (div : ∀ i ∈ D.support, d ∣ weight k i ∧ d ∣ (curveGenus k i : ℤ))
    (flat : ∀ i ∈ D.support, row h i D = 0) : 2 * d ∣ h.pairing D K := by
  have zero : h.pairing D D = 0 := by
    rw [expand_left]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [flat i hi, mul_zero]
  have p := adjunction_parity th div
  rwa [map_add, zero, add_zero] at p

end Surfaces.Eff
