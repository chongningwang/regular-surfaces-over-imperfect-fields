/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.DiagonalBoundary

/-! # A two-affine cover of the elliptic quotient -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory

namespace Surfaces.Eff

universe u


open CartesianMonoidalCategory

variable {k : Type u} [Field k]



theorem Elliptic.cover (F : EllipticCurveGeom (Spec (.of k))) :
    ∃ A B : F.toCommGrp.X.left.Opens, IsAffineOpen A ∧ IsAffineOpen B ∧
      IsAffineOpen (A ⊓ B) ∧ A ⊔ B = ⊤ := by
  let _ : F.carrier.Over (Spec (.of k)) := ⟨F.structureMap⟩
  have := curve F
  have := regular F
  have := Scheme.IsSeparated.of_isSeparated F.structureMap
  obtain ⟨A, B, hA, hB, e⟩ := F.carrier.exists_two_affine_opens (k := k)
  exact ⟨A, B, hA, hB, hA.inf hB, e⟩

end Surfaces.Eff
