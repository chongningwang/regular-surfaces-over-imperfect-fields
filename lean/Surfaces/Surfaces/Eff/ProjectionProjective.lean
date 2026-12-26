/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PlaneTrace
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-! # Dominance and the affine rings of finite plane projections -/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Surfaces.Red Scheme.Modules TauCeti.SymmetricAlgebra

namespace Surfaces.Eff.CanonicalExistence

universe u

variable (k : Type u) [Field k]

theorem patch_nonempty (i : Index.{u}) : Nonempty (patch k i) := by
  let x : plane k := ⟨⊥, Ideal.isPrime_bot, mt le_bot_iff.mp (irrelevant_ne_bot k _)⟩
  refine ⟨⟨x, ?_⟩⟩
  change coord k i ≠ 0
  unfold coord
  exact fun e ↦ (Pi.basisFun k Index.{u}).ne_zero i
    (SymmetricAlgebra.ι_injective k _ (e.trans (map_zero _).symm))

variable {k} {Y : Scheme.{u}} [Y.Over (Spec (.of k))]

private theorem generic_height (X : Scheme.{u}) [IsIntegral X] :
    (Order.height (genericPoint X) : WithBot ℕ∞) = topologicalKrullDim X := by
  rw [TauCeti.height_eq_topologicalKrullDim_closure_singleton, (genericPoint_spec _).def,
    (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq]

omit [Y.Over (Spec (.of k))] in
theorem projection_dominant_of_dim [IsIntegral Y] (dim : topologicalKrullDim Y = 2)
    (f : Y ⟶ plane k) [IsFinite f] :
    IsDominant f := by
  apply isDominant_iff_genericPoint_eq.mpr
  by_contra ne
  have lt : f (genericPoint Y) < genericPoint (plane k) :=
    lt_of_le_not_ge (genericPoint_specializes _) fun e ↦ ne
      (Specializes.antisymm (Scheme.le_iff_specializes.mp e) (genericPoint_specializes _)).eq
  have hi := (add_le_add (Order.height_le_height_apply_of_strictMono _ f.strictMono
    (genericPoint Y)) le_rfl).trans (Order.height_add_one_le lt)
  have eq := (generic_height Y).trans dim
  have e : Order.height (genericPoint Y) = 2 := WithBot.coe_eq_coe.mp eq
  have d := topologicalKrullDim_proj_add_one_le_finrank (M := Index.{u} → k) k
  change topologicalKrullDim (plane k) + 1 ≤ _ at d
  rw [← generic_height, Module.finrank_pi] at d
  have upper : Order.height (genericPoint (plane k)) + 1 ≤ 3 := by
    apply WithBot.coe_le_coe.mp
    simpa [Index] using d
  rw [e] at hi
  exact (by norm_num : ¬ (2 : ℕ∞) + 1 + 1 ≤ 3) ((add_le_add hi le_rfl).trans upper)

theorem projection_dominant (h : RegularSurface k Y) (f : Y ⟶ plane k) [IsFinite f] :
    IsDominant f := by
  have := h.integral
  exact projection_dominant_of_dim h.dimension f

end Surfaces.Eff.CanonicalExistence
