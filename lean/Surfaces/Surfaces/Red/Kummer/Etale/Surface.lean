/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Picard.EtalePicard
public import Surfaces.Red.Kummer.Etale.ModTwo
public import Surfaces.Red.Models.Projective.ProjectiveImage
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-! # Reduction to constant mod-two cohomology on normal projective surfaces -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u

open Kummer

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X)

section

variable {L : Type u} [Field L] [Algebra k L]
  (N : NormalizedChange L (Spec.algebraMap k L) (X ↘ Spec (.of k)))

include h

/-- Both the field extension and the finite surjective normalization preserve dimension. -/
theorem NormalizedChange.dimension : topologicalKrullDim N.Y = 2 := by
  have := h.proper
  have := N.finite
  have := N.surjective h
  exact (N.π.topologicalKrullDim_eq_of_isClosedMap_of_surjective N.π.isClosedMap).trans
    ((topologicalKrullDim_pullback_Spec_map_of_field (L := L) (X ↘ Spec (.of k))).trans
      h.dimension)

/-- Pull back an ample class along the projection and the finite normalization. -/
theorem NormalizedChange.ample [Algebra.IsIntegral k L] : ∃ a : LineBundleClass N.Y, a.IsAmple := by
  have := N.finite
  have : IsIntegralHom (Spec.algebraMap k L) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  obtain ⟨a, ha⟩ := h.ample
  exact ⟨_, LinearSystem.ample_inverse
    (N.π ≫ pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k L)) ha⟩

end

/-- The Kummer injection for line bundles, now with constant coefficients. -/
def Kummer.picardModTwo (S : Scheme.{u}) (two : IsUnit (2 : Γ(S, ⊤))) :
    (LineBundleClass S ⧸ (powMonoidHom (α := LineBundleClass S) 2).range) ↪ modTwoH S 2 :=
  (quotientEmbedding S two (etalePicard S)).trans (modTwoEquiv S two 2).toEquiv.toEmbedding

variable {p : ℕ} [CharP k p]

/-- For the numerical step it suffices to treat constant coefficients on normal
integral proper surfaces with an ample line bundle over the algebraic closure. -/
theorem geometric_squares_of_surface_modTwo
    (fin : ∀ (S : Scheme.{u}) [IsIntegral S] [IsNormalScheme S]
      (f : S ⟶ Spec (.of (AlgebraicClosure k))) [IsProper f], topologicalKrullDim S = 2 →
      (∃ a : LineBundleClass S, a.IsAmple) → IsUnit (2 : Γ(S, ⊤)) → Finite (modTwoH S 2)) :
    7 ≤ p → ∀ h : RegularSurface k X, GeometricSquares h := by
  intro hp h
  let K := AlgebraicClosure k
  let g := Spec.algebraMap k K
  let N := h.normalizedChange K g
  have := N.integral
  have := N.normal
  have := N.proper
  let f := N.π ≫ pullback.snd (X ↘ Spec (.of k)) g
  have two := two_isUnit (N.π ≫ pullback.fst (X ↘ Spec (.of k)) g ≫
    (X ↘ Spec (.of k))) (show 2 < p by omega)
  have := fin N.Y f (N.dimension h) (N.ample h) two
  exact Finite.of_injective _ (picardModTwo N.Y two).injective

end Surfaces.Red
