/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Ample
public import Surfaces.Red.Intersection.Sections
public import Surfaces.Red.Intersection.Nef

/-! # Nonnegativity of a nef square via the positive cone, without ample perturbations -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {K H : SchemeWeilDivisor X}

/-- The numerical properties used of a hyperplane section. -/
structure Polarization (h : RegularSurface k X) (H : SchemeWeilDivisor X) : Prop where
  effective : ∀ i, 0 ≤ H i
  positive : 0 < h.pairing H H
  nef : ∀ D, (∀ i, 0 ≤ D i) → 0 ≤ h.pairing D H

open TauCeti.AlgebraicGeometry.LineBundleClass

/-- A section defining a nonempty affine chart gives a nonzero effective divisor.
Every prime has positive intersection with it, even over a nonclosed field. -/
theorem positive_section : ∃ H : SchemeWeilDivisor X, (∀ i, 0 ≤ H i) ∧ H ≠ 0 ∧
    ∀ i, 0 < row h i H := by
  have := h.integral
  have := h.proper
  obtain ⟨a, amp⟩ := h.ample
  let x := genericPoint X
  obtain ⟨n, hn, L, eq, s, hx, aff⟩ := amp.exists_isAffineOpen_nonvanishingLocus x
  have hs : s ≠ 0 := by
    rintro rfl
    rw [Scheme.Modules.nonvanishingLocus_zero] at hx
    exact hx
  obtain ⟨H, eff, rep⟩ := h.divisor_of_nonzero L s hs
  have ne : H ≠ 0 := by
    intro hz
    rw [hz, h.line_zero] at rep
    exact Ample.nontrivial k (by rw [h.dimension]; decide) L s x hx aff rep.symm
  have pos (i : CodimensionOnePoint X) : 0 < h.pairing (Finsupp.single i 1) H := by
    let _ := curveOver k i
    have := h.prime_curve i
    have : RelativeDimensionLE 1 ((prime i).subscheme ↘ Spec (.of k)) :=
      (relativeDimensionLE_iff_of_field _).mpr (h.curveDim i).le
    have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
      k (X := (prime i).subscheme) (h.curveDim i).le
    rw [h.pairing_eq_degree, rep, eq, intersectionNumber_pow_of_isIntegral]
    exact mul_pos (by exact_mod_cast hn) (Ample.positive _ k amp)
  exact ⟨H, eff, ne, pos⟩

theorem polarization : ∃ H, h.Polarization H := by
  obtain ⟨H, eff, ne, pos⟩ := h.positive_section
  have strict (D : SchemeWeilDivisor X) (hd : ∀ i, 0 ≤ D i) (nd : D ≠ 0) :
      0 < h.pairing D H := by
    have decomp : D = ∑ i ∈ D.support, D i • Finsupp.single i (1 : ℤ) := by
      simp only [Finsupp.smul_single, Int.zsmul_eq_mul, mul_one]
      exact (Finsupp.sum_single D).symm
    rw [decomp, map_sum, LinearMap.sum_apply]
    refine Finset.sum_pos (fun i hi ↦ ?_) (Finsupp.support_nonempty_iff.mpr nd)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_pos (lt_of_le_of_ne (hd i) (Finsupp.mem_support_iff.mp hi).symm) (pos i)
  refine ⟨H, eff, strict H eff ne, fun D hd ↦ ?_⟩
  by_cases zero : D = 0
  · simp [zero]
  exact (strict D hd zero).le

theorem positive_direction (pol : h.Polarization H) (anti : h.pairing H K ≤ 0)
    (neg : h.pairing K K < 0) :
    ∃ D, 0 < h.pairing D D ∧ 0 < h.pairing D H ∧ 0 < h.pairing D K := by
  let a := -h.pairing K K
  let b := -h.pairing H K
  have ha : 1 ≤ a := by unfold a; omega
  have hb : 0 ≤ b := by unfold b; omega
  have hh : 1 ≤ h.pairing H H := pol.positive
  let D := (2 * a) • H - (2 * b + 1) • K
  have dir (E) : h.pairing D E =
      2 * a * h.pairing H E - (2 * b + 1) * h.pairing K E := by
    simp only [D, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have dk : h.pairing D K = a := by rw [dir]; unfold a b; ring
  have dh : h.pairing D H = 2 * a * h.pairing H H + (2 * b + 1) * b := by
    rw [dir, h.pairing_comm K H]
    unfold b
    ring
  refine ⟨D, ?_, ?_, by omega⟩
  · rw [dir, h.pairing_comm H D, h.pairing_comm K D, dh, dk]
    have lower : 0 < 4 * a * h.pairing H H + 4 * b ^ 2 - 1 := by
      nlinarith [mul_le_mul ha hh (by decide) (by omega)]
    convert mul_pos (show 0 < a by omega) lower using 1
    ring
  · rw [dh]
    exact add_pos_of_pos_of_nonneg (mul_pos (by omega) pol.positive) (by positivity)

/-- Riemann–Roch makes the Euler characteristic positive on a large multiple. -/
theorem positive_multiple (bounds : CohomologyBounds k X) (dual : SerreRanks k (h.line K))
    {D : SchemeWeilDivisor X} (big : 0 < h.pairing D D) :
    ∃ n : ℤ, 0 < n ∧ 0 < chi k (h.line (n • D)) := by
  let c := chi k (1 : LineBundleClass X)
  let n := (h.pairing D K).natAbs + 2 * (c.natAbs : ℤ) + 1
  have pos : 0 < n := by unfold n; omega
  have lower : -2 * c < n := by unfold n; omega
  have diff : 1 ≤ n * h.pairing D D - h.pairing D K := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ h.pairing D D by omega) pos.le
    unfold n at *
    omega
  have rr := h.riemannRoch bounds dual (n • D)
  simp only [map_zsmul, LinearMap.smul_apply, map_sub, smul_eq_mul] at rr
  refine ⟨n, pos, ?_⟩
  have := mul_le_mul_of_nonneg_left diff pos.le
  unfold c at lower
  linarith

theorem square_nonneg_of_serre {ω : InvertibleSheaf X}
    (bounds : CohomologyBounds k X) (dual : SerreRanks k (h.line K))
    (rep : h.line K = LineBundleClass.mk ω)
    (nef : TestDegrees k X ω (· ≤ 0)) : 0 ≤ h.pairing K K := by
  obtain ⟨H, pol⟩ := h.polarization
  have anti := h.antiNef_effective rep nef H pol.effective
  by_contra! neg
  obtain ⟨D, big, dh, dk⟩ := h.positive_direction pol anti neg
  obtain ⟨n, hn, pos⟩ := h.positive_multiple bounds dual big
  obtain ⟨E, eff, eq | eq⟩ := h.effective_or_dual dual (n • D) pos
  · have bad := h.antiNef_effective rep nef E eff
    rw [h.pairing_congr eq, map_zsmul, LinearMap.smul_apply, smul_eq_mul] at bad
    exact (mul_pos hn dk).not_ge bad
  · have bad := pol.nef E eff
    rw [h.pairing_congr eq, map_sub, LinearMap.sub_apply, h.pairing_comm K H,
      map_zsmul, LinearMap.smul_apply, smul_eq_mul] at bad
    exact (mul_pos hn dh).not_ge ((sub_nonneg.mp bad).trans anti)

end Surfaces.Red.RegularSurface
