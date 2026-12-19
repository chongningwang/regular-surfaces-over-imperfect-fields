/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.OddRuling
public import Surfaces.Eff.PositiveCase

/-! # The single power bound from characteristic five on

The ruling and the positive endpoint both give triviality on the finite
normalized field change. We retain this stronger conclusion for the
twisted cover argument.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {ω : InvertibleSheaf X} {L : LineBundleClass X}
  {p : ℕ} [Fact p.Prime] [CharP k p]

theorem ResolvedChange.large_pull (m : ResolvedChange h p ω) (hp : 5 ≤ p)
    (geom : SurfaceGeometryIn.{u} p) (num : NumTrivial k X L) : pullback m.b.f L = 1 := by
  have := m.b.characteristic
  have := m.A.regular.integral
  apply modification_injective m.A.σ
  rw [pullback_one]
  rcases m.program (geom m.b.F).program (by omega) with ruled | ⟨Z, run, pt⟩
  · obtain ⟨r⟩ := ruled
    exact m.cycle.large_ruling r hp (m.pull num)
  obtain ⟨g, M, _, -, n, eq, -⟩ := discrepancy_descent run.reaches (m.pull num)
  rw [eq, pt.large_trivial hp geom n, pullback_one]

theorem caseC_large_power (hp : 5 ≤ p) (test : RootNormality k p)
    (geom : SurfaceGeometryIn.{u} p) (h : RegularSurface k X) (can : IsCanonical k X ω)
    (num : NumTrivial k X (mk ω)) (nn : ¬ GeomNormal k X)
    (line : NumTrivial k X L) : L ^ p = 1 := by
  obtain ⟨m⟩ := resolved_change test (fun F _ _ ↦ (geom F).toResolutionTheory) h can num nn
  exact m.b.descend h (m.large_pull hp geom line)

end Surfaces.Eff
