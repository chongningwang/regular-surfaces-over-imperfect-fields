/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CartierRelations
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import Surfaces.Eff.BlowupModification

/-! # Recovering powers of the center from its total transform -/

public section

open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData

namespace Surfaces.Eff

universe u

variable {X Y W : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [Surjective f]

theorem radical_center_map (I : Y.IdealSheafData) (red : I.radical = I) :
    (I.comap f).map f = I := by
  refine le_antisymm ((le_radical _).trans ?_) (I.le_map_comap f)
  have cls : TopologicalSpace.Closeds.closure (I.support : Set Y) = I.support := by
    ext1
    rw [TopologicalSpace.Closeds.coe_closure, I.support.isClosed.closure_eq]
  rw [← vanishingIdeal_support, support_map, support_comap,
    TopologicalSpace.Closeds.coe_preimage, Set.image_preimage_eq _ f.surjective,
    cls, vanishingIdeal_support, red]

theorem reduced_center_radical [IsReduced W] (i : W ⟶ Y) [QuasiCompact i] :
    i.ker.radical = i.ker := by
  refine le_antisymm ?_ (le_radical _)
  intro U a ha
  obtain ⟨n, hn⟩ := ha
  rw [i.ker_apply, RingHom.mem_ker, map_pow] at hn
  rw [i.ker_apply, RingHom.mem_ker]
  exact isNilpotent_iff_eq_zero.mp ⟨n, hn⟩

/-- Multiplication in positive degrees suffices for equality of all
contracted powers of the ideal of a reduced center on an affine chart. -/
theorem center_powers_of_lift [IsReduced W] (i : W ⟶ Y) [QuasiCompact i]
    (U : Y.affineOpens) {ι : Type*} [Fintype ι] (x : ι → Γ(Y, U))
    (gen : Ideal.span (Set.range x) = i.ker.ideal U)
    (lift : ∀ n a, a ∈ (((i.ker.comap f) ^ (n + 2)).map f).ideal U →
      ∃ b : ι → Γ(Y, U), (∀ j, b j ∈ (((i.ker.comap f) ^ (n + 1)).map f).ideal U) ∧
        ∑ j, b j * x j = a) (n : ℕ) :
    (((i.ker.comap f) ^ n).map f).ideal U = (i.ker.ideal U) ^ n := by
  refine section_ideals_eq_powers _ x gen
    (fun m ↦ (((i.ker.comap f) ^ m).map f).ideal U) ?_ ?_ lift n
  · rw [pow_one, radical_center_map f _ (reduced_center_radical i)]
  intro m
  rw [← comap_pow]
  exact (i.ker ^ m).le_map_comap f U

end Surfaces.Eff
