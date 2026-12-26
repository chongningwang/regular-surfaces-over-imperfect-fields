/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MVPairing

/-! # Exactness at the two successive Mayer–Vietoris boundaries -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


namespace PairCover

variable {X : Scheme.{u}} (M : X.Modules) (C D : PairCover X) {W T : X.Opens}

def inside (W : X.Opens) : Γ(M, D.cell W) →+ cohomologyOn M 1 W :=
  localClass M _ _ W (D.row_cover W)

def twice : Γ(M, D.cell C.both) →+ Cohomology M 2 :=
  (C.outer M 1).comp (D.inside M C.both)

theorem inside_res (i : W ≤ T) (s : Γ(M, D.cell T)) :
    D.inside M W (restrict M (inf_le_inf (inf_le_inf_right D.U i)
      (inf_le_inf_right D.V i)) s) = cohomologyOnRes M 1 i (D.inside M T s) := by
  have eq (A : X.Opens) : W.ι ⁻¹ᵁ (W ⊓ A) = W.ι ⁻¹ᵁ (T ⊓ A) := by
    have et : W.ι ⁻¹ᵁ T = ⊤ := top_unique (W.ι_preimage_self.ge.trans (W.ι.preimage_mono i))
    change (W.ι ⁻¹ᵁ W) ⊓ (W.ι ⁻¹ᵁ A) = (W.ι ⁻¹ᵁ T) ⊓ (W.ι ⁻¹ᵁ A)
    rw [W.ι_preimage_self, et]
  let j : D.cell W ≤ D.cell T := inf_le_inf (inf_le_inf_right D.U i) (inf_le_inf_right D.V i)
  let z := (cohomologyOnZeroEquiv M (D.cell T)).symm s
  have h : (cohomologyOnZeroEquiv M (D.cell W)).symm (restrict M j s) =
      cohomologyOnRes M 0 j z := by
    apply (cohomologyOnZeroEquiv M _).injective
    unfold z
    rw [AddEquiv.apply_symm_apply, cohomologyOnZeroEquiv_cohomologyOnRes, AddEquiv.apply_symm_apply]
    rfl
  exact (congrArg (cut M _ _ W (D.row_cover W) 0) h).trans
    (cut_res _ (inf_le_inf_right D.U i) (inf_le_inf_right D.V i) (eq D.U) (eq D.V)
      (D.row_cover W) (D.row_cover T) i z)

theorem inside_onto [M.IsQuasicoherent] (a : IsAffineOpen (W ⊓ D.U))
    (b : IsAffineOpen (W ⊓ D.V)) : Function.Surjective (D.inside M W) := by
  have res {A : X.Opens} (e : A = W) : Function.Surjective (cohomologyOnRes M 1 e.ge) := by
    subst A
    rw [cohomologyOnRes_refl]
    exact Function.surjective_id
  have e := le_antisymm (sup_le inf_le_left inf_le_left) (D.row_cover W)
  exact (res e).comp (((AddCommGrpCat.epi_iff_surjective _).mp (epi_mayerVietorisδ M _ _ 0
    (subsingleton_cohomologyOn_succ_of_isAffineOpen M a 0)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen M b 0))).comp
      (cohomologyOnZeroEquiv M _).symm.surjective)

theorem inside_kernel (s : Γ(M, D.cell W)) (h : D.inside M W s = 0) :
    ∃ (x : Γ(M, W ⊓ D.U)) (y : Γ(M, W ⊓ D.V)),
      s = restrict M inf_le_left x - restrict M inf_le_right y := by
  let z := (cohomologyOnZeroEquiv M (D.cell W)).symm s
  have inj {A : X.Opens} (e : A = W) : Function.Injective (cohomologyOnRes M 1 e.ge) := by
    subst A
    rw [cohomologyOnRes_refl]
    exact Function.injective_id
  have e := le_antisymm (sup_le inf_le_left inf_le_left) (D.row_cover W)
  have hz : mayerVietorisδLinear M (W ⊓ D.U) (W ⊓ D.V) 0 1 rfl z = 0 := by
    rw [mayerVietorisδLinear_apply]
    exact inj e (h.trans (map_zero (cohomologyOnRes M 1 e.ge).hom).symm)
  obtain ⟨⟨x, y⟩, eq⟩ :=
    (exact_mayerVietorisFromProdLinear_mayerVietorisδLinear M _ _ 0 z).mp hz
  refine ⟨cohomologyOnZeroEquiv M _ x, cohomologyOnZeroEquiv M _ y, ?_⟩
  have hx := congrArg (cohomologyOnZeroEquiv M (D.cell W)) eq
  rw [mayerVietorisFromProdLinear_apply, map_sub, cohomologyOnZeroEquiv_cohomologyOnRes,
    cohomologyOnZeroEquiv_cohomologyOnRes, show _ = s from AddEquiv.apply_symm_apply _ s] at hx
  exact hx.symm

theorem outer_kernel (s : cohomologyOn M 1 C.both) (h : C.outer M 1 s = 0) :
    ∃ (x : cohomologyOn M 1 C.U) (y : cohomologyOn M 1 C.V),
      s = cohomologyOnRes M 1 inf_le_left x - cohomologyOnRes M 1 inf_le_right y := by
  have hz : mayerVietorisδLinear M C.U C.V 1 2 rfl s = 0 := by
    rw [mayerVietorisδLinear_apply]
    exact (C.finish_bijective M 2).injective (h.trans (map_zero (C.finish M 2)).symm)
  obtain ⟨⟨x, y⟩, eq⟩ :=
    (exact_mayerVietorisFromProdLinear_mayerVietorisδLinear M C.U C.V 1 s).mp hz
  exact ⟨x, y, eq.symm.trans (mayerVietorisFromProdLinear_apply _ _ _ _ _)⟩

end PairCover
end Surfaces.Eff.ProductTrace
