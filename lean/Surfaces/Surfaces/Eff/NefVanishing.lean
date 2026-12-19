/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NefIntersections

/-! # Eventual vanishing for a big nef divisor

Start with a large ample class. If a nonzero effective remainder is needed
to reach a multiple of the nef divisor, the index inequality gives a prime
of the remainder meeting the current class positively. The exact sequence
on that prime preserves first-cohomology vanishing.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Filter

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K T H D : SchemeWeilDivisor X} {A : Model k}

namespace NegativeTest

variable (t : NegativeTest h K T) (th : h.SerreTheory K)

include t th

theorem decrease (eff : ∀ i, 0 ≤ D i) (nef : ∀ i, 0 ≤ row h i (H + D))
    (pos : 0 < h.pairing H T) (high : 0 < h.pairing H (H + D)) :
    h.middle (-(H + D)) ≤ h.middle (-H) := by
  generalize eq : (h.pairing D T).toNat = n
  induction n using Nat.strong_induction_on generalizing H D with
  | ind n ih =>
    by_cases ne : D = 0
    · rw [ne, add_zero]
    obtain ⟨i, hi, gt⟩ := t.meeting th eff ne nef pos high
    let E := D - primeDiv i
    have eff' (j) : 0 ≤ E j := by
      unfold E
      rw [Finsupp.sub_apply, sub_nonneg]
      by_cases e : j = i
      · rw [e, primeDiv, Finsupp.single_eq_same]
        have := (eff i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm
        omega
      rw [primeDiv, Finsupp.single_eq_of_ne e]
      exact eff j
    have decomp : H + primeDiv i + E = H + D := by
      unfold E
      abel
    have lt : (h.pairing E T).toNat < n := by
      have d := pair_pos h eff ne t.positive
      have p := t.positive i
      unfold E
      rw [map_sub, LinearMap.sub_apply]
      change 0 < h.pairing (primeDiv i) T at p
      omega
    have next := ih _ lt (H := H + primeDiv i) eff'
      (by rw [decomp]; exact nef)
      (by rw [map_add, LinearMap.add_apply]; exact add_pos pos (t.positive i))
      (by rw [decomp, map_add h.pairing, LinearMap.add_apply]
          exact add_pos_of_pos_of_nonneg high (nef i)) rfl
    obtain ⟨_, step⟩ := h.middle_step i
    rw [decomp, neg_add H (primeDiv i), ← sub_eq_add_neg] at next
    exact next.trans ((step (-H)).2 (by rw [map_neg]; exact neg_neg_of_pos gt))

end NegativeTest

variable (can : CanonicalModel A) {J B : SchemeWeilDivisor A.X}
  (t : NegativeTest A.regular A.K J)

include t can

theorem nef_vanishing (nef : ∀ i, 0 ≤ row A.regular i B)
    (big : 0 < A.regular.pairing B B) :
    ∀ᶠ n : ℕ in atTop, A.regular.middle (n • (-B)) = 0 := by
  obtain ⟨H, amp, hp⟩ := ample_divisor A.regular
  obtain ⟨m, hm, van⟩ := ((eventually_gt_atTop 0).and
    (Serre.vanishing A.regular amp (A.regular.line A.K))).exists
  have zero : A.regular.middle (-(m • H)) = 0 := by
    obtain ⟨ω, dual, eq⟩ := can
    rw [A.regular.middle_dual dual eq, sub_neg_eq_add]
    obtain ⟨L, e⟩ := mk_surjective (A.regular.line (A.K + m • H))
    have := van L (by rw [e, A.regular.line_add, line_nsmul])
    rw [A.regular.middle_eq L e, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  have tn : J ≠ 0 := fun z ↦ by
    have := t.negative
    rw [z, map_zero] at this
    omega
  have bp := t.nef_positive A.serre nef (fun z ↦ by rw [z, LinearMap.zero_apply] at big; omega)
  have p : 0 < A.regular.pairing (m • H) J := by
    rw [A.regular.pairing_comm, map_nsmul, nsmul_eq_mul]
    exact mul_pos (Int.natCast_pos.mpr hm) (pair_pos A.regular t.effective tn hp)
  have q := t.big_nef_pair A.serre big bp (H := m • H)
    (fun i ↦ by rw [map_nsmul]; exact smul_nonneg (Nat.zero_le _) (hp i).le)
    (fun z ↦ by rw [z, LinearMap.zero_apply] at p; omega)
  filter_upwards [t.twisted_effective A.serre big bp (m • H), eventually_gt_atTop 0] with n a hn
  obtain ⟨E, eff, line⟩ := a
  have eq : A.regular.line (m • H + E) = A.regular.line (n • B) := by
    rw [A.regular.line_add, line, ← A.regular.line_add, add_sub_cancel]
  have pos (D) : A.regular.pairing D (m • H + E) = n * A.regular.pairing D B := by
    rw [A.regular.pairing_comm, A.regular.pairing_congr eq, map_nsmul,
      LinearMap.smul_apply, nsmul_eq_mul, A.regular.pairing_comm]
  have le := t.decrease A.serre eff (H := m • H)
    (fun i ↦ by rw [row, pos]; exact mul_nonneg (by positivity) (nef i)) p
    (by rw [pos, A.regular.pairing_comm]; exact mul_pos (Int.natCast_pos.mpr hn) q)
  have he : A.regular.line (-(m • H + E)) = A.regular.line (n • (-B)) := by
    rw [smul_neg, line_neg, line_neg, eq]
  rw [middle_congr A.regular he, zero] at le
  exact le.antisymm (A.regular.middle_nonneg _)

end Surfaces.Eff
