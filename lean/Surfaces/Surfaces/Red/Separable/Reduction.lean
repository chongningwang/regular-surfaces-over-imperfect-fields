/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Separable.Canonical
public import Surfaces.Red.GeometricReduction

/-! # Reduction of the numerically trivial branch to a separable closure -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] {p : ℕ} [ExpChar k p]

/-- One Picard quotient over an algebraic closure of the larger field suffices
for termination on the original surface as well. -/
theorem RegularSurface.finite_of_extension_squares [Algebra.IsAlgebraic k K]
    (h : RegularSurface k X) (r : RegularSurface K (scalarExtension k X K))
    (squares : GeometricSquares r) : Module.Finite ℤ h.pairing.range := by
  let Ω := AlgebraicClosure K
  have : Algebra.IsAlgebraic k Ω := Algebra.IsAlgebraic.trans k K Ω
  let f := X ↘ Spec (.of k)
  let g := Spec.algebraMap k K
  let a := Spec.algebraMap K Ω
  have comm : a ≫ g = Spec.algebraMap k Ω := by
    simp only [a, g, Spec.algebraMap, ← Spec.map_comp]
    congr 1
  let e : pullback (scalarExtension k X K ↘ Spec (.of K)) a ≅ scalarExtension k X Ω :=
    pullbackLeftPullbackSndIso f g a ≪≫ pullback.congrHom rfl comm
  let N := r.normalizedChange Ω a
  have := N.finite
  have := N.surjective r
  exact h.finite_of_power_classes Ω (N.π ≫ e.hom) (by decide : 1 < 2)
    (power_representatives 2 squares)

/-- The remaining existence input on the surface over the larger field.
The trace is tested on all finitely presented sheaves. -/
@[expose] def CanonicalExistence (K : Type u) [Field K] (Y : Scheme.{u})
    [Y.Over (Spec (.of K))] : Prop :=
  RegularSurface K Y → ∃ η : InvertibleSheaf Y, IsCanonical K Y η

/-- Transfer the trivial branch along a separable algebraic extension.
No classification of terminal models over the larger field is needed. -/
theorem RegularSurface.reduced_of_separable [Algebra.IsSeparable k K] [ExpChar K p]
    (hp : 7 ≤ p) (h : RegularSurface k X) {ω : InvertibleSheaf X} (can : IsCanonical k X ω)
    (zero : TestDegrees k X ω (· = 0)) (existence : CanonicalExistence K (scalarExtension k X K))
    (upstairs : ∀ (_ : RegularSurface K (scalarExtension k X K))
      (η : InvertibleSheaf (scalarExtension k X K)), IsCanonical K (scalarExtension k X K) η →
      TestDegrees K (scalarExtension k X K) η (· = 0) →
      GeometricallyReduced (scalarExtension k X K ↘ Spec (.of K))) :
    GeometricallyReduced (X ↘ Spec (.of k)) := by
  have r := h.separable_extension K
  obtain ⟨η, dual⟩ := existence r
  exact reduced_of_extension (K := K) (show 1 < p by omega) _
    (upstairs r η dual (h.canonical_zero_extension r can dual zero))

end Surfaces.Red
