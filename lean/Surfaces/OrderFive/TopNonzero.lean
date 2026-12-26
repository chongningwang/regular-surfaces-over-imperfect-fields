/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.Read

/-! # A nonzero top cohomology class on the covering surface -/

open Red61 Red61.Fields Red61.Charts Red61.Fan Red61.Contraction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Red61.AffineGluing
open Red61.FrobeniusDescent

namespace Surfaces.Eff.OrderFive.Residue

noncomputable section

open Surfaces.Eff.ProductTrace

set_option backward.isDefEq.respectTransparency false

open TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

/-- Exactness on the two rows reduces the kernel test to four restrictions. -/
theorem detects (s : Γ((𝟙_ S.Modules), center))
    (h : rows.twice (𝟙_ S.Modules) cols s = 0) : functional s = 0 := by
  refine rows.twice_kernel (𝟙_ S.Modules) cols functional
    (cols.inside_onto _ (cell0.symm ▸ affine 0) (cell1.symm ▸ affine 1))
    (cols.inside_onto _ (cell3.symm ▸ affine 3) (cell2.symm ▸ affine 2)) ?_ ?_ s h
  · rintro W i (rfl|rfl) x
    · apply kill side01 _ _ x
      rw [PairCover.cell, cell0, cell1]
    · apply kill side23 _ _ x
      rw [PairCover.cell, cell3, cell2, inf_comm]
  · rintro W i (rfl|rfl) x
    · apply kill side03 _ _ x
      rw [PairCover.both, inf_inf_distrib_right, cell0, cell3]
    · apply kill side12 _ _ x
      rw [PairCover.both, inf_inf_distrib_right, cell1, cell2]

theorem top_nonzero : Nontrivial (Cohomology (𝟙_ S.Modules) 2) := by
  obtain ⟨x, hx⟩ := nonzero
  exact ⟨_, 0, fun h ↦ hx (detects x h)⟩

end
end Surfaces.Eff.OrderFive.Residue
