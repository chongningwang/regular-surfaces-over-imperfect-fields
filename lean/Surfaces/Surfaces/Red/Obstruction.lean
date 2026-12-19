/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Fiber

/-! # The two alternatives on the Mori model in §4 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u v

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  {ι : Type v} [Fintype ι] [DecidableEq ι] {p : ℕ} {h : RegularSurface k Y}

/-- The degree bound on a rank-one del Pezzo model contradicts a nonzero ample
moving part M in the anticanonical formula. The remainder is tested only against
M and the anticanonical divisor A. -/
theorem delPezzo_obstruction (hp : 7 ≤ p) (A M : SchemeWeilDivisor Y)
    (big : 0 < h.pairing M M) (upper : h.pairing A A ≤ 9)
    (resA : 0 ≤ h.pairing A (A - (p - 1) • M))
    (resM : 0 ≤ h.pairing M (A - (p - 1) • M)) : False := by
  rw [map_sub, map_nsmul, nsmul_eq_mul] at resA resM
  rw [h.pairing_comm M A] at resM
  have pos : (6 : ℤ) ≤ (↑(p - 1) : ℤ) := by omega
  have cross := mul_le_mul_of_nonneg_left (show 1 ≤ h.pairing M M by omega)
    (Int.natCast_nonneg (p - 1))
  have := mul_le_mul pos (show 6 ≤ h.pairing A M by omega) (by decide) (Int.natCast_nonneg _)
  omega

namespace NumericalResolution

variable (R : NumericalResolution h p ι)

/-- Until the support is known, the anticanonical formula has an extra sum over
the components outside the general fiber and the exceptional locus over P. -/
structure Support (α : Type v) [Fintype α] [DecidableEq α] where
  z : α ↪ CodimensionOnePoint Y
  root : α
  main : α → Prop
  dec : DecidablePred main
  first : main root
  history : SupportHistory (fun i j ↦ 0 < h.entry (z i) (z j))
  separated : (∀ j, R.v j = 0) → ∀ i j, 0 < h.entry (z i) (z j) → (main i ↔ main j)
  coeff : α → ℕ
  formula : letI := dec
            ∀ t, row h t (R.K + (p - 1) • R.F + exceptional R.e R.m +
              exceptional z (fun i ↦ if main i then 0 else coeff i)) = 0

variable {α : Type v} [Fintype α] [DecidableEq α]

theorem exclude (hp : 7 ≤ p) (S : R.Support α)
    (fiber : ∀ i, i ≠ R.o →
      ((RegularSurface.prime (R.e i)).subschemeι ⁻¹'
        (RegularSurface.prime (R.e R.o)).support).Nonempty → Nonempty R.Reducible) :
    False := by
  let D := R.data (by omega)
  have hp5 : 5 ≤ p := by omega
  have balance := D.balance D.o
  rw [D.horizontalCoeff hp5] at balance
  have eq := D.sectionEq
  rw [D.horizontalCoeff hp5, show 2 - 1 = (1 : ℕ) by rfl, one_mul] at eq
  have odd := D.odd
  have cut := D.rootCut
  obtain ⟨hd, cases⟩ := classify (v := D.v D.o) (b := D.b) hp5 (by omega) (D.positive hp5 D.o)
    (by omega) (D.negative D.o) balance D.adjunction (by omega) (by omega)
  rcases cases with ⟨hc, _⟩ | ⟨_, _, he⟩
  · have all := S.history.exhausts S.main S.root S.first (S.separated (D.disjoint hp5 hd))
    obtain ⟨i, hi, he⟩ := D.has_neighbor hp5 hc hd
    obtain ⟨B⟩ := fiber i hi ((R.incidence i R.o hi).mp he)
    have bound := B.two_le hp (fun t ↦ by
      have eq := S.formula t
      simpa [exceptional, all] using eq)
    change R.c R.o = 1 at hc
    omega
  · omega

end NumericalResolution

namespace Resolution

variable {Z : Scheme.{u}} {σ : Y ⟶ Z} {multiple : SchemeWeilDivisor Z → LineBundleClass Z}
  (R : Resolution h p ι σ multiple)

/-- The global formulation uses the same numerical support. -/
abbrev Support (α : Type v) [Fintype α] [DecidableEq α] := R.numerical.Support α

variable {α : Type v} [Fintype α] [DecidableEq α]

theorem exclude (hp : 7 ≤ p) (S : R.Support α)
    (fiber : ∀ i, i ≠ R.o →
      ((RegularSurface.prime (R.e i)).subschemeι ⁻¹'
        (RegularSurface.prime (R.e R.o)).support).Nonempty → Nonempty R.Reducible) :
    False :=
  R.numerical.exclude hp S fiber

end Resolution
end Surfaces.Red
