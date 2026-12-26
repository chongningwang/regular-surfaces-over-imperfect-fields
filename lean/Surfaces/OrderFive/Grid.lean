/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.AtlasCover
import Surfaces.Eff.DoubleKernel

/-! # The two Mayer–Vietoris covers on the explicit quotient -/

open Red61 Red61.Fields Red61.Charts Red61.Fan Red61.Contraction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Red61.AffineGluing
open Red61.FrobeniusDescent

namespace Surfaces.Eff.OrderFive.Residue

noncomputable section

open Surfaces.Eff.ProductTrace

set_option backward.isDefEq.respectTransparency false

private theorem cover (x : S) : x ∈ U 0 ∨ x ∈ U 1 ∨ x ∈ U 2 ∨ x ∈ U 3 := by
  obtain ⟨i, p, rfl⟩ := quotientAtlas.chartInclusion_cover x
  change Fin 4 at i
  have h : quotientAtlas.chartInclusion i p ∈ U i := ⟨p, rfl⟩
  fin_cases i
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

def rows : PairCover S :=
  ⟨U 0 ⊔ U 1, U 2 ⊔ U 3, top_unique fun x _ ↦ by
    change (x ∈ U 0 ∨ x ∈ U 1) ∨ (x ∈ U 2 ∨ x ∈ U 3)
    have := cover x
    tauto⟩

def cols : PairCover S :=
  ⟨U 0 ⊔ U 3, U 1 ⊔ U 2, top_unique fun x _ ↦ by
    change (x ∈ U 0 ∨ x ∈ U 3) ∨ (x ∈ U 1 ∨ x ∈ U 2)
    have := cover x
    tauto⟩

private theorem cell_eq (i j l : Fin 4) (h : U j ⊓ U l ≤ U i) :
    (U i ⊔ U j) ⊓ (U i ⊔ U l) = U i := by
  rw [← sup_inf_left, sup_eq_left.mpr h]

theorem cell0 : rows.U ⊓ cols.U = U 0 :=
  cell_eq 0 1 3 ((diag diag13).le.trans (in_all 0))

theorem cell1 : rows.U ⊓ cols.V = U 1 := by
  change (U 0 ⊔ U 1) ⊓ (U 1 ⊔ U 2) = _
  rw [sup_comm (U 0)]
  exact cell_eq 1 0 2 ((diag diag02).le.trans (in_all 1))

theorem cell2 : rows.V ⊓ cols.V = U 2 := by
  change (U 2 ⊔ U 3) ⊓ (U 1 ⊔ U 2) = _
  rw [sup_comm (U 1)]
  exact cell_eq 2 3 1 (by rw [inf_comm, diag diag13]; exact in_all 2)

theorem cell3 : rows.V ⊓ cols.U = U 3 := by
  change (U 2 ⊔ U 3) ⊓ (U 0 ⊔ U 3) = _
  rw [sup_comm (U 2), sup_comm (U 0)]
  exact cell_eq 3 2 0 (by rw [inf_comm, diag diag02]; exact in_all 3)

abbrev center := cols.cell rows.both

theorem center_eq : center = torusMap.opensRange := by
  apply le_antisymm
  · rw [← diag diag02]
    have h₀ : center ≤ U 0 := by
      rw [← cell0]
      exact inf_le_left.trans (inf_le_inf inf_le_left le_rfl)
    have h₂ : center ≤ U 2 := by
      rw [← cell2]
      exact inf_le_right.trans (inf_le_inf inf_le_right le_rfl)
    exact le_inf h₀ h₂
  have r : torusMap.opensRange ≤ rows.both :=
    le_inf ((in_all 0).trans le_sup_left) ((in_all 2).trans le_sup_left)
  exact le_inf (le_inf r ((in_all 0).trans le_sup_left))
    (le_inf r ((in_all 1).trans le_sup_left))

theorem affine (i : Fin 4) : IsAffineOpen (U i) :=
  isAffineOpen_opensRange (quotientAtlas.chartInclusion i)

end
end Surfaces.Eff.OrderFive.Residue
