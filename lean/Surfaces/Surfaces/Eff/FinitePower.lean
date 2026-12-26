/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowupTower
public import Surfaces.Eff.FlatExclusion

/-! # The power bound with finite Frobenius

The full normalized change detects every non-power in its constant
field. The two exclusions for a ruling therefore apply to every
numerically trivial line.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP k p] {ω : InvertibleSheaf X} {L : LineBundleClass X}

/-- Geometry and the classical curve and resolution inputs for the power bound. -/
structure PowerInputs (p : ℕ) [Fact p.Prime] : Prop where
  geometry : SurfaceGeometryIn.{u} p
  abel : p = 2 → ∀ (F : Type u) [Field F] [CharP F p], HigherGenusAbel F
  eliminate : PointElimination.{u}

theorem caseC_finite_power (th : PowerInputs.{u} p) (fin : (frobenius k p).Finite)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (nn : ¬ GeomNormal k X) (tr : TrivialAlbanese k X) (line : NumTrivial k X L) :
    L ^ p = 1 := by
  obtain ⟨m, roots, -⟩ := full_resolution fin
    (fun F _ _ ↦ (th.geometry F).toResolutionTheory) h can num nn
  have := m.b.characteristic
  exact m.full_power roots th.geometry can num line (fun two ↦ th.abel two m.b.F)
    (m.albanese fin (PointElimination.geometric th.eliminate _) tr)

end Surfaces.Eff
