/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AffineRational
public import Surfaces.Eff.AntiNefReduction
import all Surfaces.Red.Statements

/-! # Reduction of Red 1.2 to resolution of rational singularities -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red

namespace Surfaces.Eff

universe u

/-- The remaining geometric input is restricted to projective normal surfaces
with rational modifications on every affine chart. -/
@[expose] def RationalSurfaceResolution (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] [IsSepClosed k]
    {Z : Scheme.{u}} [Z.Over (Spec (.of k))] [IsProper (Z ↘ Spec (.of k))]
    [IsIntegral Z] [IsNormalScheme Z], topologicalKrullDim Z = 2 → HasAmpleLine Z →
    (∀ U : Z.Opens, IsAffineOpen U → RationalModifications U.toScheme) →
    ∃ (D : Scheme.{u}) (_ : IsIntegral D) (g : D ⟶ Z), IsModification g ∧ HasAmpleLine D ∧
      ∀ d : D, IsRegularLocalRing (D.presheaf.stalk d)

variable {p : ℕ}

theorem RationalSurfaceResolution.heightOne [Fact p.Prime]
    (resolve : RationalSurfaceResolution.{u} p) : HeightOneResolution.{u} p := by
  intro k _ _ _ X _ r b
  obtain ⟨Z, i, n, π, m, amp, rat⟩ := b.rational_model r
  let : Z.Over (Spec (.of b.F)) := ⟨π ≫ b.Y ↘ Spec (.of b.F)⟩
  have : IsProper (Z ↘ Spec (.of b.F)) :=
    inferInstanceAs (IsProper (π ≫ b.Y ↘ Spec (.of b.F)))
  have dim := ((IsModification.birational π).topologicalKrullDim_eq_of_locallyOfFiniteType
    (Z ↘ Spec (.of b.F)) (b.Y ↘ Spec (.of b.F))).trans (b.dimension r)
  have := b.characteristic
  have := b.separably_closed
  obtain ⟨D, _, g, _, a, reg⟩ := resolve b.F (Z := Z) dim amp rat
  exact b.resolve_of_regular r (g ≫ π) a reg

theorem regularCase_of_rational_resolution {k : Type u} [Field k] [CharP k p]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] (resolve : RationalSurfaceResolution.{u} p) :
    RegularCase k X p := by
  intro hp
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right (by omega)⟩
  exact regularCase_of_heightOne resolve.heightOne hp

end Surfaces.Eff
