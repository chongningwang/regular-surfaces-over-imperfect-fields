/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import Surfaces.Eff.DoubleExact

/-! # Top cohomology on three affine opens via iterated Mayer–Vietoris -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open Surfaces.Eff.ProductTrace

namespace Surfaces.Eff.OrderFive

noncomputable section

structure Triple (X : Scheme.{0}) where
  A : X.Opens
  B : X.Opens
  C : X.Opens
  a : IsAffineOpen A
  b : IsAffineOpen B
  c : IsAffineOpen C
  cover : A ⊔ B ⊔ C = ⊤

namespace Triple

variable {X : Scheme.{0}} (T : Triple X) (M : X.Modules)

def pair : PairCover X := ⟨T.A ⊔ T.B, T.C, T.cover⟩

def grid : DoubleCover X where
  U := T.A ⊔ T.B
  V := T.C
  A := T.A ⊓ T.C
  B := T.B ⊓ T.C
  outer := T.cover
  inner := (inf_sup_right _ _ _).symm

abbrev overlap := T.grid.overlap

def delta : Γ(M, T.overlap) →+ Cohomology M 2 :=
  (T.pair.outer M 1).comp (localClass M _ _ _ T.grid.inner.ge)

private theorem onto {U V W : X.Opens} [M.IsQuasicoherent]
    (a : IsAffineOpen U) (b : IsAffineOpen V) (h : U ⊔ V = W) :
    Function.Surjective (localClass M U V W h.ge) := by
  subst W
  intro s
  obtain ⟨x,hx⟩ := (AddCommGrpCat.epi_iff_surjective _).mp
    (epi_mayerVietorisδ M U V 0 (subsingleton_cohomologyOn_succ_of_isAffineOpen M a 0)
      (subsingleton_cohomologyOn_succ_of_isAffineOpen M b 0)) s
  refine ⟨cohomologyOnZeroEquiv M _ x, ?_⟩
  simp only [localClass, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, cut_apply, cohomologyOnRes_refl]
  exact hx

theorem delta_onto [X.IsSeparated] [M.IsQuasicoherent] : Function.Surjective (T.delta M) := by
  have z : Subsingleton (cohomologyOn M 2 T.pair.U) :=
    subsingleton_cohomologyOn_sup_succ M 1
      (subsingleton_cohomologyOn_succ_of_isAffineOpen M (T.a.inf T.b) 0)
      (subsingleton_cohomologyOn_succ_of_isAffineOpen M T.a 1)
      (subsingleton_cohomologyOn_succ_of_isAffineOpen M T.b 1)
  exact (T.pair.finish_bijective M 2).surjective.comp
    (((AddCommGrpCat.epi_iff_surjective _).mp (epi_mayerVietorisδ M _ _ 1 z
      (subsingleton_cohomologyOn_succ_of_isAffineOpen M T.c 1))).comp
        (onto M (T.a.inf T.c) (T.b.inf T.c) T.grid.inner))

private theorem kernel {U V W : X.Opens} (h : U ⊔ V = W) (s : Γ(M, U ⊓ V))
    (hs : localClass M U V W h.ge s = 0) :
    ∃ (x : Γ(M,U)) (y : Γ(M,V)),
      s = restrict M inf_le_left x - restrict M inf_le_right y := by
  subst W
  let z := (cohomologyOnZeroEquiv M (U ⊓ V)).symm s
  have hz : mayerVietorisδLinear M U V 0 1 rfl z = 0 := by
    rw [mayerVietorisδLinear_apply]
    change cohomologyOnRes M 1 (le_refl (U ⊔ V)) (mayerVietorisδ M U V 0 1 rfl z) = 0 at hs
    rw [cohomologyOnRes_refl] at hs
    exact hs
  obtain ⟨⟨x,y⟩,e⟩ := (exact_mayerVietorisFromProdLinear_mayerVietorisδLinear M U V 0 z).mp hz
  refine ⟨cohomologyOnZeroEquiv M _ x, cohomologyOnZeroEquiv M _ y, ?_⟩
  have eq := congrArg (cohomologyOnZeroEquiv M (U ⊓ V)) e
  rw [mayerVietorisFromProdLinear_apply, map_sub, cohomologyOnZeroEquiv_cohomologyOnRes,
    cohomologyOnZeroEquiv_cohomologyOnRes, show _ = s from AddEquiv.apply_symm_apply _ s] at eq
  exact eq.symm

theorem sub : T.overlap ≤ T.A ⊓ T.B := inf_le_inf inf_le_left inf_le_left

private theorem compatibility (x : Γ(M, T.A ⊓ T.B)) :
    localClass M _ _ _ T.grid.inner.ge (restrict M T.sub x) =
      cohomologyOnRes M 1 (show T.pair.both ≤ T.A ⊔ T.B from inf_le_left)
        (localClass M T.A T.B _ le_rfl x) := by
  let W := T.pair.both
  have eq (U : X.Opens) : W.ι ⁻¹ᵁ (U ⊓ T.C) = W.ι ⁻¹ᵁ U := by
    have e : W.ι ⁻¹ᵁ T.C = ⊤ :=
      top_unique (W.ι_preimage_self.ge.trans (W.ι.preimage_mono inf_le_right))
    change W.ι ⁻¹ᵁ U ⊓ W.ι ⁻¹ᵁ T.C = _
    rw [e, inf_top_eq]
  let z := (cohomologyOnZeroEquiv M _).symm x
  have h : (cohomologyOnZeroEquiv M T.overlap).symm (restrict M T.sub x) =
      cohomologyOnRes M 0 T.sub z := by
    apply (cohomologyOnZeroEquiv M _).injective
    unfold z
    rw [AddEquiv.apply_symm_apply, cohomologyOnZeroEquiv_cohomologyOnRes, AddEquiv.apply_symm_apply]
    rfl
  exact (congrArg (cut M _ _ _ T.grid.inner.ge 0) h).trans
    (cut_res M inf_le_left inf_le_left (eq T.A) (eq T.B) T.grid.inner.ge le_rfl inf_le_left z)

/-- A representative is zero exactly when it comes from the three pairwise overlaps. -/
def Coboundary (s : Γ(M, T.overlap)) : Prop :=
  ∃ (x : Γ(M,T.A ⊓ T.B)) (y : Γ(M,T.A ⊓ T.C)) (z : Γ(M,T.B ⊓ T.C)),
    s - restrict M T.sub x = restrict M inf_le_left y - restrict M inf_le_right z

theorem delta_zero [M.IsQuasicoherent] (s : Γ(M, T.overlap)) :
    T.delta M s = 0 ↔ T.Coboundary M s := by
  let f := localClass M _ _ _ T.grid.inner.ge
  constructor
  · intro hs
    obtain ⟨u,v,e⟩ := T.pair.outer_kernel M (f s) hs
    have : Subsingleton (cohomologyOn M 1 T.pair.V) :=
      subsingleton_cohomologyOn_succ_of_isAffineOpen M T.c 0
    obtain ⟨x,hx⟩ := onto M T.a T.b rfl u
    refine ⟨x, kernel M T.grid.inner _ ?_⟩
    change f (_ - _) = 0
    rw [map_sub, e, Subsingleton.elim v 0, map_zero, sub_zero, ← hx]
    exact sub_eq_zero.mpr (T.compatibility M x).symm
  rintro ⟨x,y,z,e⟩
  have h := (congrArg f e).trans (localClass_kill M _ _ _ T.grid.inner.ge y z)
  rw [map_sub] at h
  have eq := (sub_eq_zero.mp h).trans (T.compatibility M x)
  refine (congrArg (T.pair.outer M 1) eq).trans ?_
  let u := localClass M T.A T.B _ le_rfl x
  have hz := cut_kill M T.pair.U T.pair.V ⊤ T.cover.ge 1 u 0
  rw [map_zero, sub_zero] at hz
  exact (congrArg (cohomologyOnTopIso M 2).hom hz).trans (map_zero _)

end Triple
end
end Surfaces.Eff.OrderFive
