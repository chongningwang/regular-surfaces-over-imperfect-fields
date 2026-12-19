/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Serre
public import Surfaces.Red.Models.Projective.Extension

/-! # Sections of high powers of a supporting divisor -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.RegularSurface

universe u

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {i : CodimensionOnePoint X}
  (first : (prime i).IsExceptionalCurveOfFirstKind)

include h first

/-- High multiples of a supporting divisor D lift sections from E for
each mD - jE with j < md. In particular both j = 0 and j = 1 are available
for the same multiple, with no vanishing hypothesis. -/
theorem supporting_powers :
    ∃ (H : SchemeWeilDivisor X) (d : ℕ), (h.line H).IsAmple ∧ 0 < d ∧
      let D := H + d • Finsupp.single i (1 : ℤ)
      row h i D = 0 ∧ LineBundleClass.pullback (prime i).subschemeι (h.line D) = 1 ∧
      (∀ t, t ≠ i → 0 < row h t D) ∧
      ∀ᶠ m : ℕ in atTop, 1 < m * d ∧ ∀ j : ℕ, j < m * d → ∀ L : InvertibleSheaf X,
        LineBundleClass.mk L = h.line (m • D - j • Finsupp.single i 1) →
        let _ := curveOver k i
        let P := (InvertibleSheaf.pullback (prime i).subschemeι).obj L
        Function.Surjective (Scheme.Modules.Hom.app
          ((ρ_ L.obj).inv ≫ L.obj ◁ (prime i).toPushforwardSubscheme) ⊤) ∧
        (Module.finrank k (Cohomology P.obj 0) : ℤ) = (j + 1 : ℤ) * weight k i ∧
        (j = 0 → LineBundleClass.mk P = 1) := by
  obtain ⟨H, d, amp, pos, zero, triv, positive⟩ := h.supporting_divisor first
  refine ⟨H, d, amp, pos, zero, triv, positive, ?_⟩
  filter_upwards [h.middle_vanishing H amp, eventually_ge_atTop 2] with m van hm
  exact ⟨lt_of_lt_of_le (show 1 < m from hm) (Nat.le_mul_of_pos_right m pos),
    fun j lt L rep ↦ h.supporting_sections first zero van j lt L rep⟩

end Surfaces.Red.RegularSurface
