/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.NonnormalCases
public import Surfaces.Geonormal.NormalityDescent
import all Surfaces.Geonormal.NormalityDescent

/-! # Theorem 7.6 over an arbitrary field -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {ω : InvertibleSheaf X} {p : ℕ}

/-- The remaining field and surface inputs for 7.6. The case theorems are
required only over F-finite separably closed fields. -/
structure NormalityInputs (p : ℕ) [Fact p.Prime] : Prop where
  geometry : SurfaceGeometryIn.{u} p
  spread : ∀ (k : Type u) [Field k] [CharP k p] (X : Scheme.{u}) [X.Over (Spec (.of k))],
    RegularSurface k X → ∀ ω : InvertibleSheaf X, IsCanonical k X ω →
      NumTrivial k X (mk ω) → SmallModel k X p
  plane : ∀ (F : Type u) [Field F] [CharP F p] [IsSepClosed F], (frobenius F p).Finite →
    PointSequence.PlaneSquare (AlgebraicClosure F)
  cases : ∀ (F : Type u) [Field F] [CharP F p] [IsSepClosed F], (frobenius F p).Finite →
    ∀ (Y : Scheme.{u}) [Y.Over (Spec (.of F))] (h : RegularSurface F Y)
      (L : InvertibleSheaf Y), IsCanonical F Y L → NumTrivial F Y (mk L) →
      CaseInputs h L p

theorem NormalityInputs.small [Fact p.Prime] (I : NormalityInputs.{u} p) (large : 13 ≤ p) :
    NormalOverSmallFields.{u} p := by
  intro F field char sep finite Y over h L can num
  exact normalOfCases large I.geometry (I.plane F finite) h can num
    (I.cases F finite Y h L can num)

/-- Theorem 7.6 conditional on the remaining inputs in the blueprint. -/
theorem geometricNormality [CharP k p] (large : 13 ≤ p)
    (inputs : ∀ [Fact p.Prime], NormalityInputs.{u} p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (deg : TestDegrees k X ω (· = 0)) :
    GeomNormal k X := by
  have : Fact p.Prime := ⟨CharP.char_is_prime_of_two_le k p (by omega)⟩
  exact normalOfSmallModel (inputs.spread k X h ω can ((numTrivial_mk ω).mpr deg))
    (inputs.small large)

end Surfaces.Geonormal
