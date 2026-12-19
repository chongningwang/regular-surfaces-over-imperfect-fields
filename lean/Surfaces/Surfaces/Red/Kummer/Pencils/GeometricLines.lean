/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Pencils.OpenPencil
public import Surfaces.Red.Kummer.Pencils.GlobalPencil
public import Surfaces.Red.Kummer.Pencils.GeometricPencil

/-! # Plane sections and separable covers for numerical finiteness -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [CharP k p] [ExpChar k p]

/-- No global extension of the pencil is needed for the numerical input. -/
theorem geometric_squares_of_open_pencils
    (pick : Kummer.OpenPencils (AlgebraicClosure k))
    (fin : Kummer.SeparableClasses (FractionRing (AlgebraicClosure k)[X])) :
    7 ≤ p → ∀ h : RegularSurface k X, GeometricSquares h := by
  intro hp
  have prime := (CharP.char_is_prime_or_zero k p).resolve_right (by omega)
  have odd := prime.odd_of_ne_two (by omega)
  have := expChar_of_injective_ringHom (algebraMap k (AlgebraicClosure k)).injective p
  have curve := (Kummer.curve_classes_iff_separable odd).mpr fin
  apply geometric_squares_of_smooth_affine _ hp
  apply Kummer.affine_of_regular_rings
  intro R _ _ _ _ _ dim
  exact pick.finite curve dim

/-- Trivial idempotents for one family of parallel lines suffice. -/
theorem geometric_squares_of_parallel_lines
    (test : Kummer.ParallelLines (AlgebraicClosure k))
    (fin : Kummer.SeparableClasses (FractionRing (AlgebraicClosure k)[X])) :
    7 ≤ p → ∀ h : RegularSurface k X, GeometricSquares h :=
  geometric_squares_of_open_pencils test.openPencils fin

/-- It suffices to control generic line fibers of standard étale plane charts
and classes on normalizations of the line in finite separable extensions. -/
theorem geometric_squares_of_line_fibers
    (test : Kummer.LineFibers (AlgebraicClosure k))
    (fin : Kummer.SeparableClasses (FractionRing (AlgebraicClosure k)[X])) :
    7 ≤ p → ∀ h : RegularSurface k X, GeometricSquares h :=
  geometric_squares_of_parallel_lines test.parallel fin

/-- Generic restriction now requires only the class group input for curves. -/
theorem geometric_squares_of_curve_classes
    (fin : Kummer.CurveClasses (AlgebraicClosure k)) :
    7 ≤ p → ∀ h : RegularSurface k X, GeometricSquares h :=
  geometric_squares_of_pencils (Kummer.surface_pencils _) fin

/-- The remaining numerical input can be restricted to separable covers. -/
theorem geometric_squares_of_separable_classes
    (fin : Kummer.SeparableClasses (FractionRing (AlgebraicClosure k)[X])) :
    7 ≤ p → ∀ h : RegularSurface k X, GeometricSquares h :=
  geometric_squares_of_parallel_lines (Kummer.parallel_lines _) fin

end Surfaces.Red
