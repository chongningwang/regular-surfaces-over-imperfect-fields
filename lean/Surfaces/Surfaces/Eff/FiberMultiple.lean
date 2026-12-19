/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiberParity
public import Surfaces.Eff.Restriction

/-! # Integral multiples of a connected fiber

The minimum of the coefficient ratios detects proportionality. Pairing
with the canonical class and applying adjunction then gives an integer
multiple of the full fiber.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K D F : SchemeWeilDivisor X} {d : ℤ}

/-- Connectedness expressed using the intersection graph. -/
@[expose] def Linked (h : RegularSurface k X) (F : SchemeWeilDivisor X) : Prop :=
  ∀ i j : F.support, Relation.ReflTransGen (fun a b ↦ 0 < h.entry a.val b.val) i j

theorem Linked.propagate (conn : Linked h F)
    (eff : ∀ i, 0 ≤ D i) (flat : ∀ i ∈ F.support, row h i D = 0)
    (i : F.support) (zero : D i = 0) (j : F.support) : D j = 0 := by
  induction conn i j with
  | refl => exact zero
  | @tail a b _ edge ih =>
    by_contra ne
    have eq := entry_zero_of_row h eff ih (flat a a.property) (Finsupp.mem_support_iff.mpr ne)
    exact (ne_of_gt edge) eq

theorem Linked.proportional (conn : Linked h F) (ne : F ≠ 0)
    (pos : ∀ i, 0 ≤ F i) (flat : ∀ i ∈ F.support, row h i F = 0)
    (supp : D.support ⊆ F.support) (orth : ∀ i ∈ F.support, row h i D = 0) :
    ∃ a b : ℤ, 0 < a ∧ a • D = b • F := by
  have gt (i) (hi : i ∈ F.support) := (pos i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm
  obtain ⟨i, hi, least⟩ := F.support.exists_min_image
    (fun j ↦ (D j : ℚ) / F j) (Finsupp.support_nonempty_iff.mpr ne)
  let E := F i • D - D i • F
  have outside (j) (hj : j ∉ F.support) : E j = 0 := by
    have hd := Finsupp.notMem_support_iff.mp (mt (@supp j) hj)
    simp [E, hd, Finsupp.notMem_support_iff.mp hj]
  have eff (j) : 0 ≤ E j := by
    by_cases hj : j ∈ F.support
    · have le := (div_le_div_iff₀ (show (0 : ℚ) < F i by exact_mod_cast gt i hi)
        (show (0 : ℚ) < F j by exact_mod_cast gt j hj)).mp (least j hj)
      rw [show E = _ from rfl, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, sub_nonneg, mul_comm (F i)]
      exact_mod_cast le
    exact (outside j hj).ge
  have z (j) (hj : j ∈ F.support) : row h j E = 0 := by
    simp only [E, map_sub, map_zsmul, flat j hj, orth j hj, smul_zero, sub_zero]
  refine ⟨F i, D i, gt i hi, sub_eq_zero.mp (show E = 0 from Finsupp.ext fun j ↦ ?_)⟩
  rw [Finsupp.zero_apply]
  by_cases hj : j ∈ F.support
  · exact conn.propagate eff z ⟨i, hi⟩ (by simp [E, mul_comm]) ⟨j, hj⟩
  exact outside j hj

theorem Linked.multiple (conn : Linked h F) (th : h.SerreTheory K)
    (pos : ∀ i, 0 ≤ F i) (flat : ∀ i ∈ F.support, row h i F = 0)
    (deg : h.pairing F K = -2 * d) (hd : 0 < d)
    (div : ∀ i ∈ F.support, d ∣ weight k i ∧ d ∣ (curveGenus k i : ℤ))
    (supp : D.support ⊆ F.support) (orth : ∀ i ∈ F.support, row h i D = 0) :
    ∃ n : ℤ, D = n • F := by
  have ne : F ≠ 0 := by
    rintro rfl
    rw [map_zero, LinearMap.zero_apply] at deg
    omega
  obtain ⟨a, b, ha, eq⟩ := conn.proportional ne pos flat supp orth
  obtain ⟨m, hm⟩ := canonical_parity (D := D) (d := d) th
    (fun i hi ↦ div i (supp hi)) (fun i hi ↦ orth i (supp hi))
  have pair := congrArg (fun Z ↦ h.pairing Z K) eq
  simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, hm, deg] at pair
  have bm : b = a * -m := by
    apply mul_right_cancel₀ (show 2 * d ≠ 0 by omega)
    linear_combination pair
  refine ⟨-m, ?_⟩
  rw [bm, mul_smul] at eq
  ext i
  have e := DFunLike.congr_fun eq i
  simp only [Finsupp.smul_apply, smul_eq_mul] at e ⊢
  exact mul_left_cancel₀ ha.ne' e

end Surfaces.Eff
