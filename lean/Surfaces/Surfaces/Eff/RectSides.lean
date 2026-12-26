/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RectRestriction

/-! # The tensor of the two first boundaries vanishes on the four sides -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


open scoped TensorProduct

namespace PairCover

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  {p : Z ⟶ X} {q : Z ⟶ Y} {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)}
  (M : X.Modules) (N : Y.Modules) (C : PairCover X) (D : PairCover Y)
  [M.IsQuasicoherent] [N.IsQuasicoherent]
  (H : IsPullback p q a b)
  {W T : Z.Opens}
  (i : W ≤ p ⁻¹ᵁ C.both) (j : W ≤ q ⁻¹ᵁ D.both)
  (F : Γ(coeff p q M N, W) →+ (Cohomology M 1 ⊗[k] Cohomology N 1))
  (read : ∀ s t, F (tile M N (p := p) (q := q) i j s t) = C.first M s ⊗ₜ[k] D.first N t)

include H read

theorem side_left {U : X.Opens} (side : U = C.U ∨ U = C.V)
    (hu : IsAffineOpen U) (hv : IsAffineOpen D.both) (ht : IsAffineOpen T)
    (e : T = p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ D.both) (l : W ≤ T) (z : Γ(coeff p q M N, T)) :
    F (restrict _ l z) = 0 := by
  have r : C.both ≤ U := by
    rcases side with rfl | rfl
    · exact inf_le_left
    · exact inf_le_right
  refine tile_induction M N H hu hv ht e (fun x ↦ F (restrict _ l x) = 0) ?_ ?_ z
  · intro s t
    rw [tile_res, ← tile_left M N i j r, read, first_res M C r side, TensorProduct.zero_tmul]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy, add_zero]

theorem side_right {V : Y.Opens} (side : V = D.U ∨ V = D.V)
    (hu : IsAffineOpen C.both) (hv : IsAffineOpen V) (ht : IsAffineOpen T)
    (e : T = p ⁻¹ᵁ C.both ⊓ q ⁻¹ᵁ V) (l : W ≤ T) (z : Γ(coeff p q M N, T)) :
    F (restrict _ l z) = 0 := by
  have r : D.both ≤ V := by
    rcases side with rfl | rfl
    · exact inf_le_left
    · exact inf_le_right
  refine tile_induction M N H hu hv ht e (fun x ↦ F (restrict _ l x) = 0) ?_ ?_ z
  · intro s t
    rw [tile_res, ← tile_right M N i j r, read, first_res N D r side, TensorProduct.tmul_zero]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy, add_zero]

end PairCover
end Surfaces.Eff.ProductTrace
