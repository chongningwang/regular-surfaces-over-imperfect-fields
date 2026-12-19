/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Etale.Sequence
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Classes modulo squares and the image of the Kummer boundary -/

public section
noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Kummer

universe u

variable {G : Type*} [CommGroup G] (S : Scheme.{u}) (h : IsUnit (2 : Γ(S, ⊤)))

/-- Viewing degree one cohomology multiplicatively, the boundary kills exactly squares. -/
theorem ker_boundary (e : G ≃* Multiplicative (H1 S)) :
    ((boundary S h).toMultiplicative.comp e.toMonoidHom).ker =
      (powMonoidHom (α := G) 2).range := by
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  change boundary S h (e x).toAdd = 0 ↔ ∃ y, y ^ 2 = x
  rw [boundary_eq_zero_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e.symm (Multiplicative.ofAdd y), e.injective ?_⟩
    rw [map_pow, e.apply_symm_apply, pow_two]
    exact congrArg Multiplicative.ofAdd hy
  · rintro ⟨y, rfl⟩
    refine ⟨(e y).toAdd, ?_⟩
    rw [map_pow, pow_two]
    rfl

/-- With the identity comparison this embeds H¹ modulo doubles into H² of μ₂.
A Picard comparison gives the same embedding for line bundles modulo squares. -/
def quotientEmbedding (e : G ≃* Multiplicative (H1 S)) :
    (G ⧸ (powMonoidHom (α := G) 2).range) ↪ H2 S :=
  let f := (boundary S h).toMultiplicative.comp e.toMonoidHom
  let q := (QuotientGroup.quotientMulEquivOfEq (ker_boundary S h e).symm).trans
    (QuotientGroup.quotientKerEquivRange f)
  q.toEquiv.toEmbedding.trans
    ((Function.Embedding.subtype _).trans Multiplicative.toAdd.toEmbedding)

/-- The Picard comparison needed to interpret the boundary on line bundles. -/
abbrev PicardComparison := LineBundleClass S ≃* Multiplicative (H1 S)

include h in
theorem finite_squares (e : PicardComparison S) (fin : Finite (H2 S)) :
    Finite (LineBundleClass S ⧸ (powMonoidHom (α := LineBundleClass S) 2).range) :=
  Finite.of_injective _ (quotientEmbedding S h e).injective

end Surfaces.Red.Kummer
