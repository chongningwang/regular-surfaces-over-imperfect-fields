/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Linearization
public import Surfaces.Eff.QuotientTrace

/-! # Dualizing lines on diagonal quotients by roots of unity -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

open Surfaces.Red Surfaces.Eff.FiniteDuality

namespace Surfaces.Eff.QuotientTrace

universe u


open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] {n : ℕ} [NeZero n]
    {X Y : Over (Spec (.of k))} {q : Y ⟶ X} {d : PointAction (Mu.group k n) Y}

/-- A μₙ quotient of a scheme with a trivial dualizing line admits a dualizing line.
The splitting uses the weight-zero projector also when the characteristic divides n. -/
theorem mu_line (g : FiniteTorsor (H := Mu.group k n) d q)
    [IsIntegral X.left] [IsProper X.hom] {K : InvertibleSheaf Y.left} {m : ℕ}
    (top : TopLine m Y K) (triv : mk K = 1) (dim : topologicalKrullDim X.left = m) :
    ∃ L : InvertibleSheaf X.left, TopLine m X L := by
  let _ : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  let _ : Y.left.Over (Spec (.of k)) := ⟨Y.hom⟩
  have : q.left.IsOver (Spec (.of k)) := ⟨Over.w q⟩
  have : IsProper Y.hom := top.1
  have := isNoetherian_of_finiteType Y.hom
  have := isNoetherian_of_finiteType X.hom
  have := Scheme.IsSeparated.of_isSeparated X.hom
  have : IsFinite q.left := g.finite
  have : Flat q.left := g.flat
  have : LocallyOfFinitePresentation q.left :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let s := splitOfUnit q.left (Mu.retraction g _) (Mu.retraction_unit g _)
  obtain ⟨e⟩ := mk_eq_one_iff.mp triv
  obtain ⟨L, h⟩ := s.line (k := k) (top.2.2.iso e.symm)
  exact ⟨L, inferInstance, dim, h⟩

end Surfaces.Eff.QuotientTrace
