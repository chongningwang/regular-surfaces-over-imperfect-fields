/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.Rays

/-! # Improving the last ray bound by invariance -/

open Red61 Red61.Fields Red61.Charts Red61.Fan Red61.Contraction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Red61.AffineGluing
open Red61.FrobeniusDescent

namespace Surfaces.Eff.OrderFive.Residue

noncomputable section

/-- At the last ray the lowest term of D comes from w ∂ₜ.
Its coefficient cannot vanish at any weight strictly between -5 and 0. -/
theorem improve {x : K} (hx : x ∈ torusRing) (dx : delta x = 0)
    (h : ∀ v, ¬Miss x v → -4 ≤ wt 3 v) (v : Lattice) (hv : ¬Miss x v) :
    0 ≤ wt 3 v := by
  suffices ∀ n : ℕ, ∀ w, ¬Miss x w → min 0 (n - (4 : ℤ)) ≤ wt 3 w by
    simpa using this 4 v hv
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro w hw
    have b := ih w hw
    by_contra bad
    have ne : ((-w.1 : ℤ) : k) ≠ 0 := by
      rw [Ne, CharP.intCast_eq_zero_iff k 5]
      norm_num [wt, value, ray] at b bad
      omega
    apply hw
    intro a
    let u := dualExp w + (1, -1)
    have high (z : Lattice) (hz : wt 3 z < wt 3 w) := not_not.mp
      (show ¬¬Miss x z from fun e ↦ by have := ih z e; omega)
    have van (z : Lattice) (hz : wt 3 (dualExp z) < wt 3 w) (c : k) :
        res (term c z * x) = 0 := by
      simpa only [dualExp, sub_sub_cancel] using high _ hz c
    let d := a / (u.1 : k)
    have eq := res_delta (torusRing.mul_mem (term_mem d u) hx)
    rw [Derivation.leibniz, dx, smul_zero, zero_add, smul_eq_mul, mul_comm x, term,
      delta_term, add_mul, add_mul, map_add, map_add, van u (by
        norm_num [wt, ray, value, dualExp, u]; omega), van ((1, 0) + u) (by
        norm_num [wt, ray, value, dualExp, u]; omega), zero_add, zero_add] at eq
    have e : u.1 = -w.1 := by simp [u, dualExp]; omega
    rw [show u + (-1, 1) = dualExp w by
      rw [show u = dualExp w + (1, -1) from rfl, add_assoc,
        show ((1, -1) : Lattice) + (-1, 1) = 0 by decide, add_zero],
      show d * u.1 = a from div_mul_cancel₀ _ (by rwa [e])] at eq
    exact eq

end
end Surfaces.Eff.OrderFive.Residue
