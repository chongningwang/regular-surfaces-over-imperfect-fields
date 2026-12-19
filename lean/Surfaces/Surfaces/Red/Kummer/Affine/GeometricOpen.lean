/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Affine.AffineChart

/-! # Testing the numerical hypothesis on the geometric normalization -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X)

/-- The restricted global classes on a common affine open admit halves in their image. -/
@[expose] def GeometricDivisibleOpen (h : RegularSurface k X) : Prop :=
  let K := AlgebraicClosure k
  let g := Spec.algebraMap k K
  let N := h.normalizedChange K g
  let f := N.π ≫ pullback.snd (X ↘ Spec (.of k)) g
  let _ := N.integral
  let _ : IsProper f := N.proper
  let _ := isNoetherian_of_finiteType f
  let _ : N.Y.Over (Spec (.of K)) := ⟨f⟩
  let _ : LocallyOfFiniteType (N.Y ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType f)
  Kummer.HasDivisibleOpen K (N.dimension h)

theorem geometricSquares_iff_divisibleOpen : GeometricSquares h ↔ GeometricDivisibleOpen h := by
  let K := AlgebraicClosure k
  let g := Spec.algebraMap k K
  let N := h.normalizedChange K g
  let f := N.π ≫ pullback.snd (X ↘ Spec (.of k)) g
  have := N.integral
  have := N.normal
  have : IsProper f := N.proper
  have := isNoetherian_of_finiteType f
  let : N.Y.Over (Spec (.of K)) := ⟨f⟩
  have : LocallyOfFiniteType (N.Y ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType f)
  exact Kummer.finite_picard_iff_divisibleOpen K (N.dimension h)

theorem RegularSurface.finite_of_divisibleOpen (div : GeometricDivisibleOpen h) :
    Module.Finite ℤ h.pairing.range :=
  h.finite_of_geometric_squares ((geometricSquares_iff_divisibleOpen h).mpr div)

/-- A factorial chart on the normalization after extension to the algebraic closure
suffices for the numerical hypothesis on the original surface and the resolutions. -/
theorem geometric_squares_of_factorial_chart {U : Scheme.{u}} [IsAffine U] [Nonempty U]
    [UniqueFactorizationMonoid Γ(U, ⊤)]
    (j : U ⟶ (h.normalizedChange (AlgebraicClosure k)
      (Spec.algebraMap k (AlgebraicClosure k))).Y) [IsOpenImmersion j] :
    GeometricSquares h := by
  let K := AlgebraicClosure k
  let g := Spec.algebraMap k K
  let N := h.normalizedChange K g
  let f := N.π ≫ pullback.snd (X ↘ Spec (.of k)) g
  have := N.integral
  have := N.normal
  have : IsProper f := N.proper
  have := isNoetherian_of_finiteType f
  let : N.Y.Over (Spec (.of K)) := ⟨f⟩
  have : LocallyOfFiniteType (N.Y ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType f)
  exact Kummer.finite_picard_of_factorial_chart K (N.dimension h) j

end Surfaces.Red
