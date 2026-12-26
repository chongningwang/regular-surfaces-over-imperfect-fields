/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.CoverDuality

/-! # Exactness of the four sides for quasi-coherent coefficients -/

open Red61 Red61.Fields Red61.Charts Red61.Fan Red61.Contraction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Red61.AffineGluing
open Red61.FrobeniusDescent

namespace Surfaces.Eff.OrderFive.Residue

noncomputable section

open Surfaces.Eff.ProductTrace TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory
set_option backward.isDefEq.respectTransparency false

private local instance : S.Over (Spec (.of ell)) := ⟨sToBase⟩

theorem center_le (i : Fin 4) : center ≤ U i := center_eq.le.trans (in_all i)
abbrev edge (i : Fin 4) := U (i - 1) ⊓ U i
theorem toEdge (i : Fin 4) : center ≤ edge i := le_inf (center_le _) (center_le _)

theorem center_affine : IsAffineOpen center := by
  have := Scheme.IsSeparated.of_isSeparated sToBase
  rw [center_eq, ← diag diag02]
  exact (affine 0).inf (affine 2)

variable (M : S.Modules)

theorem onto [M.IsQuasicoherent] : Function.Surjective (rows.twice M cols) := by
  have := Scheme.IsSeparated.of_isSeparated sToBase
  have van (i j : Fin 4) : Subsingleton (cohomologyOn M 2 (U i ⊔ U j)) :=
    subsingleton_cohomologyOn_sup_succ M 1
      (subsingleton_cohomologyOn_succ_of_isAffineOpen M ((affine i).inf (affine j)) 0)
      (subsingleton_cohomologyOn_succ_of_isAffineOpen M (affine i) 1)
      (subsingleton_cohomologyOn_succ_of_isAffineOpen M (affine j) 1)
  apply rows.twice_onto M cols (van 0 1) (van 2 3)
  refine cols.inside_onto M ?_ ?_
  · rw [PairCover.both, inf_inf_distrib_right, cell0, cell3]
    exact (affine 0).inf (affine 3)
  · rw [PairCover.both, inf_inf_distrib_right, cell1, cell2]
    exact (affine 1).inf (affine 2)

theorem twice_scalar (r : Γ(S, ⊤)) (m : Γ(M, center)) :
    rows.twice M cols (S.presheaf.map center.leTop.op r • m) =
      r • rows.twice M cols m :=
  (rows.grid cols).boundary_smul M r m

def Kills {X : Scheme.{0}} (rows cols : PairCover X) (M : X.Modules) (V : X.Opens) :=
  ∀ i : cols.cell rows.both ≤ V, ∀ x : Γ(M, V),
  rows.twice M cols (ProductTrace.restrict M i x) = 0

private theorem kills_aux {X : Scheme.{0}} (rows cols : PairCover X) (M : X.Modules) :
    (Kills rows cols M (cols.cell rows.U) ∧ Kills rows cols M (cols.cell rows.V)) ∧
    Kills rows cols M (rows.both ⊓ cols.U) ∧ Kills rows cols M (rows.both ⊓ cols.V) := by
  have l : Kills rows cols M (cols.cell rows.U) ∧ Kills rows cols M (cols.cell rows.V) := by
    have e (x : Γ(M, cols.cell rows.U)) (y : Γ(M, cols.cell rows.V)) :
        rows.twice M cols (ProductTrace.restrict M
          (inf_le_inf (inf_le_inf_right _ (inf_le_left : rows.both ≤ rows.U))
            (inf_le_inf_right _ inf_le_left)) x) -
        rows.twice M cols (ProductTrace.restrict M
          (inf_le_inf (inf_le_inf_right _ (inf_le_right : rows.both ≤ rows.V))
            (inf_le_inf_right _ inf_le_right)) y) = 0 := by
      rw [← map_sub, PairCover.twice, AddMonoidHom.comp_apply, map_sub,
        cols.inside_res M inf_le_left x, cols.inside_res M inf_le_right y]
      exact (congrArg (cohomologyOnTopIso M 2).hom (cut_kill M rows.U rows.V ⊤
        rows.cover.ge 1 (cols.inside M _ x) (cols.inside M _ y))).trans (map_zero _)
    exact ⟨fun _ x ↦ by simpa using e x 0, fun _ y ↦ by simpa using e 0 y⟩
  have r : Kills rows cols M (rows.both ⊓ cols.U) ∧ Kills rows cols M (rows.both ⊓ cols.V) := by
    have e := localClass_kill M _ _ _ (cols.row_cover rows.both)
    constructor
    · intro _ x
      apply (congrArg (rows.outer M 1) _).trans (map_zero _)
      simpa [PairCover.inside] using e x 0
    · intro _ y
      apply (congrArg (rows.outer M 1) _).trans (map_zero _)
      simpa [PairCover.inside] using e 0 y
  exact ⟨l, r⟩

theorem kills_edge (i : Fin 4) : Kills rows cols M (edge i) := by
  obtain ⟨l, r⟩ := kills_aux rows cols M
  rw [PairCover.cell, PairCover.cell, cell0, cell1, cell3, cell2] at l
  rw [PairCover.both, inf_inf_distrib_right, cell0, cell3,
    inf_inf_distrib_right, cell1, cell2] at r
  fin_cases i
  · rw [edge, inf_comm]; exact r.1
  · exact l.1
  · exact r.2
  · rw [edge, inf_comm]; exact l.2

end
end Surfaces.Eff.OrderFive.Residue
