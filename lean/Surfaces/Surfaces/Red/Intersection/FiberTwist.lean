/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Theory
public import Surfaces.Red.Intersection.Sections

/-! # Twisting by a square-zero prime of negative canonical degree -/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (h : RegularSurface k X) {t : CodimensionOnePoint X} {K D : SchemeWeilDivisor X}

/-- A prime of square zero meets effective divisors nonnegatively. In case
of equality every component has zero intersection with the prime. -/
theorem effective_fiber (sq : h.entry t t = 0) (eff : ∀ i, 0 ≤ D i) :
    0 ≤ row h t D ∧ (row h t D = 0 → ∀ i ∈ D.support, h.entry t i = 0) := by
  have decomp : D = ∑ i ∈ D.support, D i • Finsupp.single i (1 : ℤ) := by
    simp only [Finsupp.smul_single, Int.zsmul_eq_mul, mul_one]
    exact (Finsupp.sum_single D).symm
  have eq : row h t D = ∑ i ∈ D.support, D i * h.entry t i := by
    conv => lhs; rw [decomp]
    simp only [row, map_sum, map_smul, pairing_single, one_mul, smul_eq_mul]
  have nn (i : CodimensionOnePoint X) : 0 ≤ h.entry t i := by
    by_cases e : t = i
    · rw [← e, sq]
    exact (h.entry_facts e).2
  rw [eq]
  have pos (i) (_ : i ∈ D.support) := mul_nonneg (eff i) (nn i)
  refine ⟨Finset.sum_nonneg pos, fun zero i hi ↦ ?_⟩
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg pos).mp zero i hi)).resolve_left
    (Finsupp.mem_support_iff.mp hi)

/-- For D of fiber degree zero, adding sufficiently many copies of the
fiber gives an effective representative still orthogonal to the fiber. -/
theorem effective_twist (serre : h.SerreTheory K) (sq : h.entry t t = 0)
    (neg : row h t K < 0) (zero : row h t D = 0) :
    ∃ (n : ℕ) (E : SchemeWeilDivisor X),
      h.line E = h.line (D + n • Finsupp.single t 1) ∧
        ∀ i ∈ E.support, h.entry t i = 0 := by
  let F : SchemeWeilDivisor X := Finsupp.single t 1
  let n := (2 * chi k (1 : LineBundleClass X) + h.pairing D (D - K)).natAbs + 1
  have ff : h.pairing F F = 0 := by unfold F; rw [pairing_single, sq, mul_zero]
  change h.pairing F D = 0 at zero
  change h.pairing F K < 0 at neg
  have orth : h.pairing F (D + n • F) = 0 := by
    rw [map_add, map_nsmul, zero, ff, smul_zero, add_zero]
  have pos : 0 < chi k (h.line (D + n • F)) := by
    have rr := h.riemannRoch serre.bounds serre.dual (D + n • F)
    have e : h.pairing D (D + n • F - K) = h.pairing D (D - K) := by
      rw [map_sub, map_add, map_nsmul, h.pairing_comm D F, zero, smul_zero, add_zero, map_sub]
    rw [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, e,
      map_sub (h.pairing F), orth, zero_sub, nsmul_eq_mul] at rr
    have low := mul_le_mul_of_nonneg_left (show 1 ≤ -h.pairing F K by omega) (Int.natCast_nonneg n)
    unfold n at *
    omega
  obtain ⟨E, eff, rep⟩ := h.effective_or_dual serre.dual _ pos
  have ⟨nn, van⟩ := h.effective_fiber sq eff
  change 0 ≤ h.pairing F E at nn
  rcases rep with rep | rep
  · refine ⟨n, E, rep, van ?_⟩
    change h.pairing F E = 0
    rw [h.pairing_comm, h.pairing_congr rep, h.pairing_comm, orth]
  · rw [h.pairing_comm, h.pairing_congr rep, h.pairing_comm, map_sub, orth, sub_zero] at nn
    exact (neg.not_ge nn).elim

end Surfaces.Red.RegularSurface
