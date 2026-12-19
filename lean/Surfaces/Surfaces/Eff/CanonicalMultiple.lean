/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Irregularity

/-! # An effective anticanonical multiple

Use the last nonzero first cohomology to bound the first effective
multiple. This is useful when the anticanonical class itself has no
known effective representative.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A : Model k} {m : ℕ}

theorem PositiveEnd.canonical_square (pt : PositiveEnd A) : 0 < A.regular.pairing A.K A.K := by
  simpa only [map_neg, LinearMap.neg_apply, neg_neg] using pt.square_pos pt.anti

theorem chi_anticanonical_succ (A : Model k) (m : ℕ) :
    chi k (A.regular.line ((m + 1) • (-A.K))) =
      chi k (A.regular.line (m • (-A.K))) + (m + 1) * A.regular.pairing A.K A.K := by
  have a := A.regular.riemannRoch A.serre.bounds A.serre.dual ((m + 1) • (-A.K))
  have b := A.regular.riemannRoch A.serre.bounds A.serre.dual (m • (-A.K))
  simp only [map_sub, map_nsmul, map_neg, LinearMap.neg_apply, LinearMap.smul_apply,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at a b
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  linear_combination a - b

theorem PositiveEnd.effective (pt : PositiveEnd A)
    (last : LastTwist A.regular (-A.K) m) :
    ∃ D, EffectiveMultiple A.regular (-A.K) D (m + 1) := by
  have van := last.vanish (m + 1) (by omega)
  rw [neg_neg] at van
  have a := chi_lower A.regular ((m + 1) • A.K)
  have prod : A.regular.line ((m + 1) • A.K) * A.regular.line (m • (-A.K)) =
      A.regular.line A.K := by
    rw [← A.regular.line_add, succ_nsmul, smul_neg, add_right_comm, add_neg_cancel, zero_add]
  rw [van, add_zero, chi_dual A.serre.dual prod] at a
  obtain ⟨T, t⟩ := pt.2.2
  have pos : 0 < chi k (A.regular.line ((m + 1) • (-A.K))) := by
    rw [chi_anticanonical_succ]
    exact add_pos_of_nonneg_of_pos a (mul_pos (by positivity) pt.canonical_square)
  have b : 0 ≤ A.regular.pairing ((m + 1) • (-A.K)) T := by
    rw [map_nsmul, map_neg, LinearMap.smul_apply, LinearMap.neg_apply, nsmul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg _) (neg_nonneg.mpr t.negative.le)
  obtain ⟨D, eff, rep⟩ := t.effective_of_chi A.serre b pos
  refine ⟨D, by omega, eff, ?_⟩
  rw [← map_nsmul]
  exact LinearMap.ext (A.regular.pairing_congr rep)

end Surfaces.Eff
