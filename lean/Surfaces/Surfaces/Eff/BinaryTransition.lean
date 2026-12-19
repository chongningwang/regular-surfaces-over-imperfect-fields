/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Binary

/-! # Changing coordinates at infinity
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial

noncomputable section

namespace Binary

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
  (D : Binary k) (i : Fin 2)

omit [CommRing k] [Algebra k S] in
theorem cancel_pow (u : Sˣ) :
    (u⁻¹).val ^ (D.r * D.d) * u.val ^ D.e = (u⁻¹).val ^ (D.r * D.d - D.e) := by
  have e := congrArg (fun x : Sˣ ↦ x.val)
    (show u⁻¹ ^ (D.r * D.d) * u ^ D.e = u⁻¹ ^ (D.r * D.d - D.e) by
      conv_lhs => left; rw [← Nat.sub_add_cancel D.he, pow_add]
      rw [mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, mul_one])
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using e

theorem reverse_zero (u : Sˣ) :
    aeval (u⁻¹).val (D.branch 1) = (u⁻¹).val ^ (D.r * D.d) * aeval u.val (D.branch 0) := by
  rw [D.infinity, D.zero, mul_add, mul_left_comm _ (algebraMap _ _ D.a), D.cancel_pow,
    mul_comm _ (algebraMap _ _ D.b)]

theorem reverse (u : Sˣ) :
    aeval (u⁻¹).val (D.branch i.rev) =
      (u⁻¹).val ^ (D.r * D.d) * aeval u.val (D.branch i) := by
  fin_cases i
  · exact D.reverse_zero u
  · have e := D.reverse_zero u⁻¹
    rw [inv_inv] at e
    change aeval (u⁻¹).val (D.branch 0) = _ * aeval u.val (D.branch 1)
    rw [e, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]

theorem other_point (u : Sˣ) (t : S) (eq : t ^ D.r = aeval u.val (D.branch i)) :
    ((u⁻¹).val ^ D.d * t) ^ D.r = aeval (u⁻¹).val (D.branch i.rev) := by
  rw [mul_pow, ← pow_mul, Nat.mul_comm, D.reverse, eq]

end Binary

end

end Surfaces.Eff
