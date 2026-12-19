/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Step

/-! # Bounded first cohomology in positive and negative directions -/

public section
noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry Filter

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {A : SchemeWeilDivisor X}

/-- Along the ray A, adding D in the positive direction or subtracting D in the
negative direction eventually does not increase the first cohomology. -/
def Decreases (A D : SchemeWeilDivisor X) : Prop :=
  ∀ B : SchemeWeilDivisor X, ∀ᶠ n : ℕ in atTop,
    h.middle (B + n • A + D) ≤ h.middle (B + n • A) ∧
    h.middle (B - n • A - D) ≤ h.middle (B - n • A)

theorem decreases_prime (t : CodimensionOnePoint X) (pos : 0 < row h t A) :
    h.Decreases A (Finsupp.single t 1) := by
  obtain ⟨b, step⟩ := h.middle_step t
  intro B
  let T : SchemeWeilDivisor X := Finsupp.single t 1
  filter_upwards [eventually_ge_atTop (b - row h t B - row h t T + 1).toNat,
    eventually_ge_atTop (row h t B + 1).toNat] with n hn hn'
  have lo : (n : ℤ) ≤ (n : ℤ) * row h t A :=
    le_mul_of_one_le_right (Int.natCast_nonneg n) pos
  have big : b < row h t (B + n • A + T) := by
    rw [map_add, map_add, map_nsmul, nsmul_eq_mul]
    omega
  have neg : row h t (B - n • A) < 0 := by
    rw [map_sub, map_nsmul, nsmul_eq_mul]
    omega
  have hp := (step _).1 big
  rw [show B + n • A + T - Finsupp.single t 1 = B + n • A from add_sub_cancel_right _ _] at hp
  exact ⟨hp, (step _).2 neg⟩

theorem decreases_add {D E : SchemeWeilDivisor X} (d : h.Decreases A D) (e : h.Decreases A E) :
    h.Decreases A (D + E) := by
  intro B
  filter_upwards [d B, e (B + D), e (B - D)] with n a b c
  rw [add_right_comm B D (n • A)] at b
  have m := c.2
  rw [sub_right_comm B D (n • A)] at m
  rw [← add_assoc, ← sub_sub]
  exact ⟨b.1.trans a.1, m.trans a.2⟩

theorem decreases (eff : ∀ t, 0 ≤ A t) (pos : ∀ t, 0 < row h t A) : h.Decreases A A := by
  classical
  have zero : h.Decreases A 0 := fun _ ↦ Eventually.of_forall fun _ ↦ by simp
  have single (t : CodimensionOnePoint X) (m : ℕ) :
      h.Decreases A (Finsupp.single t (m : ℤ)) := by
    induction m with
    | zero => simpa using zero
    | succ m ih =>
      rw [Nat.cast_succ, Finsupp.single_add]
      exact h.decreases_add ih (h.decreases_prime t (pos t))
  have sum (S : Finset (CodimensionOnePoint X)) :
      h.Decreases A (∑ t ∈ S, Finsupp.single t (A t)) := by
    induction S using Finset.induction_on with
    | empty => simpa using zero
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact h.decreases_add (by simpa [Int.toNat_of_nonneg (eff i)] using single i (A i).toNat) ih
  have final : h.Decreases A (A.sum Finsupp.single) := sum A.support
  rwa [Finsupp.sum_single] at final

theorem middle_bound (eff : ∀ t, 0 ≤ A t) (pos : ∀ t, 0 < row h t A)
    (B : SchemeWeilDivisor X) :
    ∃ c : ℤ, ∀ᶠ n : ℕ in atTop, h.middle (B + n • A) ≤ c ∧ h.middle (B - n • A) ≤ c := by
  obtain ⟨N, H⟩ := eventually_atTop.mp (h.decreases eff pos B)
  refine ⟨max (h.middle (B + N • A)) (h.middle (B - N • A)), eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨le_max_left _ _, le_max_right _ _⟩
  | succ n hn ih =>
    rw [succ_nsmul, ← add_assoc, ← sub_sub]
    exact ⟨(H n hn).1.trans ih.1, (H n hn).2.trans ih.2⟩

end Surfaces.Red.RegularSurface
