/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PellDivisors
public import Surfaces.Red.Intersection.PositiveCone

/-! # A polarization of negative canonical degree

Riemann–Roch rules out positive square in the orthogonal complement.
The equality case follows by testing integral linear combinations.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {H K D E : SchemeWeilDivisor X}

/-- An effective divisor positive on every integral curve, with negative
canonical intersection. -/
structure NegativeTest (h : RegularSurface k X) (K H : SchemeWeilDivisor X) : Prop where
  effective : ∀ i, 0 ≤ H i
  positive : ∀ i, 0 < row h i H
  negative : h.pairing K H < 0

namespace NegativeTest

variable (t : NegativeTest h K H) (th : h.SerreTheory K)

include t

theorem square : 0 < h.pairing H H := by
  have ne : H ≠ 0 := by
    intro z
    have n := t.negative
    rw [z, map_zero] at n
    exact lt_irrefl _ n
  exact pair_pos h t.effective ne t.positive

include th

theorem effective_of_chi (nonneg : 0 ≤ h.pairing D H) (good : 0 < chi k (h.line D)) :
    ∃ E, (∀ i, 0 ≤ E i) ∧ h.line E = h.line D := by
  obtain ⟨E, eff, eq | eq⟩ := h.effective_or_dual th.dual _ good
  · exact ⟨E, eff, eq⟩
  have bad := pair_nonneg h eff (fun i ↦ (t.positive i).le)
  rw [h.pairing_congr eq H, map_sub, LinearMap.sub_apply] at bad
  exact t.negative.not_ge (nonneg.trans (sub_nonneg.mp bad)) |>.elim

theorem hodge (orth : h.pairing D H = 0) : h.pairing D D ≤ 0 := by
  by_contra! big
  obtain ⟨n, pos, good⟩ := h.positive_multiple th.bounds th.dual big
  have z : h.pairing (n • D) H = 0 := by
    rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, orth, mul_zero]
  obtain ⟨E, eff, line⟩ := t.effective_of_chi th z.ge good
  have zero : E = 0 := by
    by_contra ne
    have lt := pair_pos h eff ne t.positive
    rw [h.pairing_congr line, z] at lt
    exact lt_irrefl _ lt
  have a := h.pairing_congr line D
  rw [zero, map_zero, LinearMap.zero_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul] at a
  exact (mul_pos pos big).ne a

theorem orthogonal_zero (orth : h.pairing D H = 0) (zero : h.pairing D D = 0)
    (e : h.pairing E H = 0) : h.pairing D E = 0 := by
  have le (n : ℤ) : 2 * n * h.pairing D E + h.pairing E E ≤ 0 := by
    have eq : h.pairing (n • D + E) H = 0 := by
      rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply,
        smul_eq_mul, orth, e, mul_zero, add_zero]
    have l := t.hodge th eq
    simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      zero, h.pairing_comm E D] at l
    linarith
  let m : ℤ := (h.pairing E E).natAbs + 1
  have pos : 0 < 2 * m := by unfold m; omega
  have bound : -h.pairing E E < 2 * m := by unfold m; omega
  rcases lt_trichotomy 0 (h.pairing D E) with a | a | a
  · have := le_mul_of_one_le_right pos.le (show 1 ≤ h.pairing D E by omega)
    have := le m
    omega
  · exact a.symm
  · have g := le_mul_of_one_le_right pos.le (show 1 ≤ -h.pairing D E by omega)
    have l := le (-m)
    rw [mul_neg] at g
    rw [mul_neg, neg_mul] at l
    omega

theorem hodge_zero (orth : h.pairing D H = 0) (zero : h.pairing D D = 0)
    (E : SchemeWeilDivisor X) : h.pairing D E = 0 := by
  let R := h.pairing H H • E - h.pairing E H • H
  have z : h.pairing R H = 0 := by
    simp only [R, map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have e := t.orthogonal_zero th orth zero z
  simp only [R, map_sub, map_zsmul, smul_eq_mul, orth, mul_zero, sub_zero] at e
  exact (mul_eq_zero.mp e).resolve_left t.square.ne'

end NegativeTest

end Surfaces.Eff
