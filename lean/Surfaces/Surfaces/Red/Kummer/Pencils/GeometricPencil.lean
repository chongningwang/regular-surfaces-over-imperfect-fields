/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.ClassGroups.CurveNorm

/-! # The two inputs for the generic fiber approach to numerical finiteness -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [CharP k p] [ExpChar k p]

/-- Choose a pencil on the smooth affine chart and control its generic ideal classes.
This supplies the numerical input for the surface and for the witness resolutions. -/
theorem geometric_squares_of_pencils
    (pick : Kummer.SurfacePencils (AlgebraicClosure k))
    (fin : Kummer.CurveClasses (AlgebraicClosure k)) :
    7 ≤ p → ∀ h : RegularSurface k X, GeometricSquares h :=
  geometric_squares_of_smooth_affine (Kummer.affine_of_pencils pick fin)

end Surfaces.Red
