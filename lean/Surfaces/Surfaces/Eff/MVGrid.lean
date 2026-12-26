/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MVClasses

/-! # Products of sections and inner boundaries on the two-cover grid -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


variable {X : Scheme.{u}} (M N : X.Modules) {U V W : X.Opens}

def rect (l : W ≤ U) (r : W ≤ V) (s : Γ(M, U)) (t : Γ(N, V)) : Γ(M ⊗ N, W) :=
  tmulRight M (restrict N r t) (restrict M l s)

theorem rect_res {T : X.Opens} (i : T ≤ W) (l : W ≤ U) (r : W ≤ V)
    (s : Γ(M, U)) (t : Γ(N, V)) :
    restrict (M ⊗ N) i (rect M N l r s t) = rect M N (i.trans l) (i.trans r) s t := by
  unfold rect
  exact (map_tmulRight M (homOfLE i) (restrict N r t) (restrict M l s)).trans
    (by change tmulRight M (restrict N i _) (restrict M i _) = _
        rw [restrict_comp, restrict_comp])

namespace PairCover

variable (D : PairCover X)

abbrev cell (W : X.Opens) := (W ⊓ D.U) ⊓ (W ⊓ D.V)

theorem left (W : X.Opens) : D.cell W ≤ W := inf_le_left.trans inf_le_left

theorem right (W : X.Opens) : D.cell W ≤ D.both :=
  inf_le_inf (inf_le_right : W ⊓ D.U ≤ D.U) inf_le_right

theorem row_cover (W : X.Opens) : W ≤ (W ⊓ D.U) ⊔ (W ⊓ D.V) := by
  rw [← inf_sup_left, D.cover, inf_top_eq]

def row (W : X.Opens) (s : Γ(M, W)) (t : Γ(N, D.both)) : cohomologyOn (M ⊗ N) 1 W :=
  localClass (M ⊗ N) _ _ W (D.row_cover W) (rect M N (D.left W) (D.right W) s t)

theorem row_res (i : W ≤ U) (s : Γ(M, U)) (t : Γ(N, D.both)) :
    D.row M N W (restrict M i s) t =
      cohomologyOnRes (M ⊗ N) 1 i (D.row M N U s t) := by
  have eq (A : X.Opens) : W.ι ⁻¹ᵁ (W ⊓ A) = W.ι ⁻¹ᵁ (U ⊓ A) := by
    have eu : W.ι ⁻¹ᵁ U = ⊤ := top_unique (W.ι_preimage_self.ge.trans (W.ι.preimage_mono i))
    change (W.ι ⁻¹ᵁ W) ⊓ (W.ι ⁻¹ᵁ A) = (W.ι ⁻¹ᵁ U) ⊓ (W.ι ⁻¹ᵁ A)
    rw [W.ι_preimage_self, eu]
  let j : D.cell W ≤ D.cell U := inf_le_inf (inf_le_inf_right D.U i) (inf_le_inf_right D.V i)
  let z := (cohomologyOnZeroEquiv (M ⊗ N) (D.cell U)).symm
    (rect M N (D.left U) (D.right U) s t)
  have h : (cohomologyOnZeroEquiv (M ⊗ N) (D.cell W)).symm
      (rect M N (D.left W) (D.right W) (restrict M i s) t) =
      cohomologyOnRes (M ⊗ N) 0 j z := by
    apply (cohomologyOnZeroEquiv _ _).injective
    rw [AddEquiv.apply_symm_apply, cohomologyOnZeroEquiv_cohomologyOnRes]
    unfold z
    rw [AddEquiv.apply_symm_apply]
    refine Eq.trans ?_ (rect_res M N j (D.left U) (D.right U) s t).symm
    unfold rect
    rw [restrict_comp]
  exact (congrArg (cut (M ⊗ N) _ _ W (D.row_cover W) 0) h).trans
    (cut_res _ (inf_le_inf_right D.U i) (inf_le_inf_right D.V i) (eq D.U) (eq D.V)
      (D.row_cover W) (D.row_cover U) i z)

theorem tmulRight_sub (s t : Γ(N, W)) (x : Γ(M, W)) :
    tmulRight M (s - t) x = tmulRight M s x - tmulRight M t x := by
  rw [eq_sub_iff_add_eq, ← tmulRight_add, sub_add_cancel]

theorem row_kill (W : X.Opens) (s : Γ(M, W)) (t : Γ(N, D.U)) (v : Γ(N, D.V)) :
    D.row M N W s (restrict N inf_le_left t - restrict N inf_le_right v) = 0 := by
  let a := rect M N (inf_le_left : W ⊓ D.U ≤ W) inf_le_right s t
  let b := rect M N (inf_le_left : W ⊓ D.V ≤ W) inf_le_right s v
  unfold row
  refine Eq.trans ?_ (localClass_kill _ _ _ _ (D.row_cover W) a b)
  apply congrArg
  unfold a b
  rw [rect_res, rect_res]
  unfold rect
  rw [map_sub, restrict_comp, restrict_comp]
  exact tmulRight_sub M N _ _ _

end PairCover
end Surfaces.Eff.ProductTrace
