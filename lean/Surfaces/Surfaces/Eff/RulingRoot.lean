/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PositiveCase

/-! # Height descent for an effective twist of the anticanonical class

The effective twist contributes to the same correction as the exceptional
discrepancy in the derivative argument.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {ω : InvertibleSheaf X} {L : LineBundleClass X}
  {p : ℕ} [Fact p.Prime] [CharP k p]

namespace ResolvedChange

variable (m : ResolvedChange h p ω)

theorem via_twist {Z : Model m.b.F} (g : m.A.Y ⟶ Z.X) [IsModification g]
    (cmp : EffectiveDiscrepancy m.model Z g) {D : SchemeWeilDivisor Z.X}
    (eff : ∀ i, 0 ≤ D i) (c : AlphaCover m.b.F p (-Z.K + D)) {M : LineBundleClass Z.X}
    (eq : pullback m.A.σ (pullback m.b.f L) = pullback g M)
    (triv : pullback c.b.f M = 1) : L ^ p = 1 := by
  have := m.b.characteristic
  have := m.A.regular.integral
  have := h.integral
  have := h.regularScheme
  refine c.descend m.A.regular (m.A.σ ≫ m.b.f) m.height g ?_ (by rw [← pullback_comp, eq]) triv
  obtain ⟨Q, good, lift⟩ := cmp.negative 1
  rw [one_smul, one_smul] at lift
  obtain ⟨T, pos, line⟩ := pull_effective Z.regular m.A.regular g eff
  obtain ⟨B, rep, pres⟩ := c.cls.transform Z.regular m.A.regular g
  have e : m.A.regular.line B = m.A.regular.line ((1 : ℕ) • (-m.K + (Q + T))) := by
    rw [one_smul, ← add_assoc, m.A.regular.line_add (-m.K + Q), line, rep, Z.regular.line_add,
      pullback_mul, lift]
  exact m.root_equation Nat.one_pos (fun i ↦ add_nonneg (good i) (pos i)) e _ pres

end ResolvedChange

end Surfaces.Eff
