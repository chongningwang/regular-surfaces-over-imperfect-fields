/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Linearization

/-! # Duality on a product of two proper integral curves

The classical product formula expresses the dualizing line as an exterior tensor
product. See Stacks, Tags 0C10 and 0E6R, applied to the projection.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

variable {k : Type u} [Field k]

variable (A B : Over (Spec (.of k)))

/-- Exterior tensor product of invertible sheaves. -/
@[expose] def exterior (K : InvertibleSheaf A.left) (L : InvertibleSheaf B.left) :
    InvertibleSheaf (A ⊗ B).left :=
  ((InvertibleSheaf.pullback (fst A B).left).obj K).tensorProduct
    ((InvertibleSheaf.pullback (snd A B).left).obj L)

theorem exterior_class (K : InvertibleSheaf A.left) (L : InvertibleSheaf B.left) :
    mk (exterior A B K L) = pullback (fst A B).left (mk K) * pullback (snd A B).left (mk L) := by
  rw [exterior, mk_tensorProduct, pullback_mk, pullback_mk]

theorem exterior_trivial :
    mk (exterior A B (InvertibleSheaf.trivial A.left) (InvertibleSheaf.trivial B.left)) = 1 := by
  rw [exterior_class, mk_trivial, mk_trivial, pullback_one, pullback_one, one_mul]

/-- The product formula for the dualizing modules of proper integral curves
admitting dualizing lines. No smoothness or geometric integrality is required. -/
@[expose] def ProductDuality (k : Type u) [Field k] : Prop :=
  ∀ {A B : Over (Spec (.of k))} [IsIntegral A.left] [IsIntegral B.left]
    {K : InvertibleSheaf A.left} {L : InvertibleSheaf B.left},
    TopLine 1 A K → TopLine 1 B L → TopLine 2 (A ⊗ B) (exterior A B K L)

end

end Surfaces.Eff
