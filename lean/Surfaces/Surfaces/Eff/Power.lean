/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FinitePower
public import Surfaces.Eff.EulerDescent
public import Surfaces.Eff.SpreadSurface

/-! # Case C over arbitrary fields of positive characteristic

The proof uses a simultaneous model of the surface and the line class.
All numerical conditions descend via Euler characteristics. No comparison
of the two dualizing lines is needed.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP k p] {ω : InvertibleSheaf X} {L : LineBundleClass X}

/-- The exponent in case C, with no finiteness condition on the ground field. -/
theorem caseC_power (th : PowerInputs.{u} p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (nn : ¬ GeomNormal k X) (tr : TrivialAlbanese k X) (line : NumTrivial k X L) :
    L ^ p = 1 := by
  obtain ⟨F, _, _, _, fin, Y, _, g, M, s, rfl, q⟩ := FieldLimit.with_line p h L
  obtain ⟨Ω, can'⟩ := (th.geometry F).canonical s
  have bound := caseC_finite_power th fin s can' (FieldLimit.canonical q h s can can' num)
    (FieldLimit.nonnormal q nn) (FieldLimit.trivial q s tr) (FieldLimit.numerical q h s line)
  rw [← pullback_pow, bound, pullback_one]

end Surfaces.Eff
