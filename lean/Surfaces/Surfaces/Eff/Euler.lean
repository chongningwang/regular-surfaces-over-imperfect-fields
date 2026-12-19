/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Intersection

/-! # The Picard group when the Euler characteristic is positive

The canonical line may have a nonzero effective correction. Apply
Riemann–Roch on the regular model itself. The second alternative would
make the sum of this correction and an effective divisor numerically
trivial, so both must vanish.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {ω : InvertibleSheaf X} {L : LineBundleClass X}
  {D E : SchemeWeilDivisor X}

include h in
theorem chi_numTrivial (can : IsCanonical k X ω) (n : NumTrivial k X L) :
    chi k L = chi k (1 : LineBundleClass X) := by
  obtain ⟨K, hk⟩ := h.line_surjective (mk ω)
  obtain ⟨A, rfl⟩ := h.line_surjective L
  have dual : SerreRanks k (h.line K) := hk.symm ▸ h.serreRanks can
  have rr := h.riemannRoch h.cohomologyBounds dual A
  rw [numTrivial_pair h n] at rr
  omega

theorem sum_effective_zero (d : ∀ i, 0 ≤ D i) (e : ∀ i, 0 ≤ E i)
    (n : NumTrivial k X (h.line (D + E))) : D = 0 ∧ E = 0 := by
  have eq := effective_zero h (A := D + E) (fun i ↦ by
    rw [Finsupp.add_apply]
    exact add_nonneg (d i) (e i)) n
  have hd : D = 0 := by
    apply Finsupp.ext
    intro i
    rw [Finsupp.zero_apply]
    have := DFunLike.congr_fun eq i
    rw [Finsupp.add_apply, Finsupp.zero_apply] at this
    exact le_antisymm (by have := e i; omega) (d i)
  exact ⟨hd, by simpa [hd] using eq⟩

theorem picard_alternatives (can : IsCanonical k X ω)
    (pos : 0 < chi k (1 : LineBundleClass X))
    (eff : ∀ i, 0 ≤ E i) (num : NumTrivial k X (mk ω * h.line E))
    (n : NumTrivial k X L) : L = 1 ∨ (E = 0 ∧ L = mk ω) := by
  have := h.proper
  obtain ⟨K, hk⟩ := h.line_surjective (mk ω)
  obtain ⟨A, rfl⟩ := h.line_surjective L
  have dual : SerreRanks k (h.line K) := hk.symm ▸ h.serreRanks can
  obtain ⟨D, d, rep | rep⟩ := h.effective_or_dual dual A (by
    rw [chi_numTrivial h can n]
    exact pos)
  · left
    rw [← rep, effective_zero h d (rep.symm ▸ n), h.line_zero]
  · have nz : NumTrivial k X (h.line (D + E)) := by
      rw [h.line_add, rep, line_sub, hk, div_eq_mul_inv, mul_right_comm]
      exact num.mul n.inv
    obtain ⟨hd, he⟩ := sum_effective_zero h d eff nz
    rw [hd, h.line_zero, line_sub, hk, eq_comm, div_eq_one] at rep
    exact Or.inr ⟨he, rep.symm⟩

theorem square_of_two {G : Type*} [Group G] {x a : G}
    (one : x = 1 ∨ x = a) (two : x ^ 2 = 1 ∨ x ^ 2 = a) : x ^ 2 = 1 := by
  rcases two with t | rfl
  · exact t
  rcases one with rfl | e
  · simp
  rw [pow_two] at e
  have eq := mul_left_cancel (show x * x = x * 1 by rw [mul_one]; exact e.symm)
  rw [eq, one_pow]

theorem picard_square (can : IsCanonical k X ω)
    (pos : 0 < chi k (1 : LineBundleClass X))
    (eff : ∀ i, 0 ≤ E i) (num : NumTrivial k X (mk ω * h.line E))
    (n : NumTrivial k X L) : L ^ 2 = 1 := by
  have := h.proper
  have t := fun {M} (m : NumTrivial k X M) ↦
    (picard_alternatives h can pos eff num m).imp_right And.right
  exact square_of_two (t n) (t (n.pow _))

end Surfaces.Eff
