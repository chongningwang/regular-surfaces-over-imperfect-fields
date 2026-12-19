/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiberProjection

/-! # Effective representatives after twisting along the ruling

A positive base twist of a numerically trivial line has linearly growing
Euler characteristic. The dual has negative degree on the general fiber.
Consequently a sufficiently large twist has an effective vertical divisor.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X B : Scheme.{u}} [X.Over (Spec (.of k))]
  [B.Over (Spec (.of k))] [B.IsCurveOver k]
  (h : RegularSurface k X) {g : X ⟶ B} (base : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k))
  {K A D H : SchemeWeilDivisor X} {M : LineBundleClass B}

include base in
theorem equal_fiberDegree (rep : h.line H = pullback g M)
    (pos : 0 < eulerDegree k M) (eq : h.line D = h.line A) :
    fiberDegree g D = fiberDegree g A := by
  have e := h.pairing_congr eq H
  rw [fiber_pairing h base rep D, fiber_pairing h base rep A] at e
  exact mul_right_cancel₀ pos.ne' e

include base in
theorem twist_positive (th : h.SerreTheory K) (rep : h.line H = pullback g M)
    (pos : 0 < eulerDegree k M) (vert : fiberDegree g H = 0)
    (neg : fiberDegree g K < 0) (num : NumTrivial k X (h.line A)) :
    ∃ n : ℕ, 0 < chi k (h.line (A + n • H)) := by
  let c := chi k (1 : LineBundleClass X)
  let n := (2 * c).natAbs + 1
  have hd : h.pairing H (A + n • H - K) = -(fiberDegree g K * eulerDegree k M) := by
    rw [map_sub, map_add, h.pairing_comm H A, numTrivial_pair h num, map_nsmul,
      fiber_pairing h base rep H, vert, zero_mul, smul_zero, zero_add, zero_sub,
      h.pairing_comm H K, fiber_pairing h base rep K]
  have low : 1 ≤ h.pairing H (A + n • H - K) := by
    rw [hd]
    exact Int.add_one_le_iff.mpr (neg_pos.mpr (mul_neg_of_neg_of_pos neg pos))
  have bound := mul_le_mul_of_nonneg_left low (Int.natCast_nonneg n)
  have rr := h.riemannRoch th.bounds th.dual (A + n • H)
  rw [map_add, LinearMap.add_apply, numTrivial_pair h num, map_nsmul, LinearMap.smul_apply,
    nsmul_eq_mul] at rr
  refine ⟨n, ?_⟩
  have e : -(2 * c) < (n : ℤ) := by unfold n; omega
  unfold c at e
  omega

include base in
theorem vertical_twist (th : h.SerreTheory K) (rep : h.line H = pullback g M)
    (pos : 0 < eulerDegree k M) (vert : fiberDegree g H = 0)
    (neg : fiberDegree g K < 0) {L : LineBundleClass X} (num : NumTrivial k X L) :
    ∃ (D : SchemeWeilDivisor X) (n : ℕ), (∀ i, 0 ≤ D i) ∧ fiberDegree g D = 0 ∧
      h.line D = L * pullback g (M ^ n) := by
  obtain ⟨A, rfl⟩ := h.line_surjective L
  have zero : fiberDegree g A = 0 := by
    apply mul_right_cancel₀ pos.ne'
    rw [zero_mul, ← fiber_pairing h base rep, numTrivial_pair h num]
  obtain ⟨n, good⟩ := twist_positive h base th rep pos vert neg num
  have twist : fiberDegree g (A + n • H) = 0 := by
    rw [map_add, zero, map_nsmul, vert, smul_zero, add_zero]
  obtain ⟨D, eff, e | e⟩ := h.effective_or_dual th.dual _ good
  · exact ⟨D, n, eff, (equal_fiberDegree h base rep pos e).trans twist,
      by rw [e, h.line_add, line_nsmul, rep, pullback_pow]⟩
  have eq := equal_fiberDegree h base rep pos e
  rw [map_sub, twist, sub_zero] at eq
  exact (neg.not_ge (eq ▸ fiberDegree_nonneg g eff)).elim

end Surfaces.Eff
