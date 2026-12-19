/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.IndexSection
public import Surfaces.Red.Duality.Serre

/-! # Vanishing for negative multiples on a positive endpoint

Start with one sufficiently negative ample multiple. Riemann–Roch
and the index identity compare it with the negative multiples in
question. Subtraction of effective components cannot increase first
cohomology because every prime has positive square.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Filter

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K T H : SchemeWeilDivisor X} {A : Model k}

theorem middle_congr (h : RegularSurface k X) {D E : SchemeWeilDivisor X}
    (eq : h.line D = h.line E) : h.middle D = h.middle E := by
  obtain ⟨L, e⟩ := mk_surjective (h.line D)
  rw [h.middle_eq L e, h.middle_eq L (e.trans eq)]

theorem NegativeTest.twisted_effective (t : NegativeTest h K T)
    (th : h.SerreTheory K) (big : 0 < h.pairing H H) (pos : 0 < h.pairing H T)
    (B : SchemeWeilDivisor X) :
    ∀ᶠ n : ℕ in atTop, ∃ D, (∀ i, 0 ≤ D i) ∧ h.line D = h.line (n • H - B) := by
  let b := -h.pairing H B - h.pairing B H - h.pairing H K
  let c := h.pairing B B + h.pairing B K + 2 * chi k (1 : LineBundleClass X)
  filter_upwards [eventually_ge_atTop (h.pairing B T).toNat,
    eventually_ge_atTop (1 - b).toNat, eventually_ge_atTop (1 - c).toNat] with n na nb nc
  apply t.effective_of_chi th
  · rw [map_sub, LinearMap.sub_apply, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    have := le_mul_of_one_le_right (Int.natCast_nonneg n) (show 1 ≤ h.pairing H T from pos)
    omega
  have rr := h.riemannRoch th.bounds th.dual (n • H - B)
  simp only [map_sub, LinearMap.sub_apply, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at rr
  have eq : 2 * chi k (h.line (n • H - B)) = n * (n * h.pairing H H + b) + c := by
    unfold b c
    linear_combination rr
  have := le_mul_of_one_le_right (Int.natCast_nonneg n) (show 1 ≤ h.pairing H H from big)
  have := le_mul_of_one_le_right (Int.natCast_nonneg n)
    (show 1 ≤ (n : ℤ) * h.pairing H H + b by omega)
  omega

namespace PositiveEnd

variable (pt : PositiveEnd A) {D B : SchemeWeilDivisor A.X}

include pt

theorem square_pos (pos : ∀ i, 0 < row A.regular i B) : 0 < A.regular.pairing B B := by
  obtain ⟨H, -, ne, -⟩ := A.regular.positive_section
  obtain ⟨i, -⟩ := Finsupp.support_nonempty_iff.mpr ne
  have eq := pt.rank (primeDiv i) B B
  have a : 0 < A.regular.pairing (primeDiv i) (primeDiv i) := by
    rw [show A.regular.pairing (primeDiv i) (primeDiv i) = _ from row_prime _ _ _]
    exact pt.2.1 i
  exact pos_of_mul_pos_right (eq.symm ▸ mul_pos (pos i) (pos i)) a.le

theorem decrease (eff : ∀ i, 0 ≤ D i) (neg : ∀ i, row A.regular i B < 0) :
    A.regular.middle (B - D) ≤ A.regular.middle B := by
  classical
  let dips (E : SchemeWeilDivisor A.X) := ∀ U : SchemeWeilDivisor A.X,
    (∀ i, row A.regular i U < 0) →
    A.regular.middle (U - E) ≤ A.regular.middle U ∧ (∀ i, row A.regular i (U - E) < 0)
  have zero : dips 0 := fun U hu ↦ by simpa using hu
  have plus {P Q} (hp : dips P) (hq : dips Q) : dips (P + Q) := by
    intro U hu
    obtain ⟨a, b⟩ := hp U hu
    obtain ⟨c, d⟩ := hq _ b
    rw [← sub_sub]
    exact ⟨c.trans a, d⟩
  have single (j) : dips (primeDiv j) := by
    intro U hu
    obtain ⟨_, step⟩ := A.regular.middle_step j
    refine ⟨(step U).2 (hu j), fun i ↦ ?_⟩
    rw [map_sub, row_prime]
    exact sub_neg_of_lt (lt_trans (hu i) (pt.entry_pos i j))
  have mult (j) (n : ℕ) : dips (Finsupp.single j (n : ℤ)) := by
    induction n with
    | zero => simpa using zero
    | succ n ih =>
      rw [Nat.cast_succ, Finsupp.single_add]
      exact plus ih (single j)
  have total (S : Finset (CodimensionOnePoint A.X)) :
      dips (∑ j ∈ S, Finsupp.single j (D j)) := by
    induction S using Finset.induction_on with
    | empty => simpa using zero
    | @insert j S fresh ih =>
      rw [Finset.sum_insert fresh]
      exact plus (by simpa [Int.toNat_of_nonneg (eff j)] using mult j (D j).toNat) ih
  have all : dips (D.sum Finsupp.single) := total D.support
  rw [Finsupp.sum_single] at all
  exact (all B neg).1

theorem vanishing (pos : ∀ i, 0 < row A.regular i B) :
    ∀ᶠ n : ℕ in atTop, A.regular.middle (n • (-B)) = 0 := by
  obtain ⟨H, amp, hp⟩ := ample_divisor A.regular
  obtain ⟨m, hm, van⟩ := ((eventually_gt_atTop 0).and
    (Serre.vanishing A.regular amp (A.regular.line A.K))).exists
  have zero : A.regular.middle (-(m • H)) = 0 := by
    obtain ⟨ω, can, eq⟩ := pt.1
    rw [A.regular.middle_dual can eq, sub_neg_eq_add]
    obtain ⟨L, e⟩ := mk_surjective (A.regular.line (A.K + m • H))
    have := van L (by rw [e, A.regular.line_add, line_nsmul])
    rw [A.regular.middle_eq L e, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  obtain ⟨T, t⟩ := pt.2.2
  have tn : T ≠ 0 := by
    intro z
    have := t.negative
    rw [z, map_zero] at this
    omega
  have bt : 0 < A.regular.pairing B T := by
    rw [A.regular.pairing_comm]
    exact pair_pos A.regular t.effective tn pos
  filter_upwards [t.twisted_effective A.serre (pt.square_pos pos) bt (m • H)] with n h
  obtain ⟨E, eff, line⟩ := h
  have le := pt.decrease (B := -(m • H)) eff (fun i ↦ by
    rw [map_neg, map_nsmul, nsmul_eq_mul]
    exact neg_neg_of_pos (mul_pos (Int.natCast_pos.mpr hm) (hp i)))
  have eq : A.regular.line (-(m • H) - E) = A.regular.line (n • (-B)) := by
    rw [line_sub, line, ← line_sub, smul_neg, show -(m • H) - (n • B - m • H) = -(n • B) by abel]
  rw [middle_congr A.regular eq, zero] at le
  exact le.antisymm (A.regular.middle_nonneg _)

end PositiveEnd

end Surfaces.Eff
