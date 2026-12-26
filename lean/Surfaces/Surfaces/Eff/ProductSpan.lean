/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.InnerSpan

/-! # Generation of top cohomology by product cocycles -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory

namespace Surfaces.Eff

universe u


open CartesianMonoidalCategory LocalBoundary

variable {k : Type u} [Field k]

theorem outer_span {Y : Scheme.{u}} (M : Y.Modules) (U V : Y.Opens)
    (e : U ⊔ V = ⊤) (u : Subsingleton (cohomologyOn M 2 U))
    (v : Subsingleton (cohomologyOn M 2 V)) (y : Cohomology M 2) :
    ∃ z : cohomologyOn M 1 (U ⊓ V), (cohomologyOnTopIso M 2).hom
      (cohomologyOnRes M 2 e.ge (mayerVietorisδ M U V 1 2 rfl z)) = y := by
  have onto {W : Y.Opens} (h : W = ⊤) : Function.Surjective (cohomologyOnRes M 2 h.ge) := by
    subst W
    rw [cohomologyOnRes_refl]
    exact Function.surjective_id
  obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso (cohomologyOnTopIso M 2).hom).surjective y
  obtain ⟨s, rfl⟩ := onto e t
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).mp (epi_mayerVietorisδ M U V 1 u v) s
  exact ⟨z, rfl⟩

namespace Binary

variable (F : Over (Spec (.of k))) (D : Binary k)

theorem vertical_vanishing (A : F.left.Opens) (u : IsAffineOpen A) :
    Subsingleton (cohomologyOn (𝟙_ (F ⊗ D.obj).left.Modules) 2
      ((fst F D.obj).left ⁻¹ᵁ A)) := by
  let W := (fst F D.obj).left ⁻¹ᵁ A
  let g := (snd F D.obj).left
  let U := W ⊓ g ⁻¹ᵁ (D.ι 0).opensRange
  let V := W ⊓ g ⁻¹ᵁ (D.ι 1).opensRange
  have eq : U ⊔ V = W := by
    have t : g ⁻¹ᵁ (D.ι 0).opensRange ⊔ g ⁻¹ᵁ (D.ι 1).opensRange = ⊤ :=
      congrArg (fun L ↦ g ⁻¹ᵁ L) D.two_charts
    unfold U V
    rw [← inf_sup_left, t, inf_eq_left.mpr le_top]
  have hu : IsAffineOpen U := affine_rectangle F.hom D.obj.hom u (isAffineOpen_opensRange (D.ι 0))
  have hv : IsAffineOpen V := affine_rectangle F.hom D.obj.hom u (isAffineOpen_opensRange (D.ι 1))
  have huv : IsAffineOpen (U ⊓ V) := by
    have e : U ⊓ V = W ⊓ g ⁻¹ᵁ D.both := by
      exact (inf_inf_distrib_left W (g ⁻¹ᵁ (D.ι 0).opensRange)
        (g ⁻¹ᵁ (D.ι 1).opensRange)).symm
    rw [e]
    have hd : IsAffineOpen D.both := by
      rw [both, ← D.overlap_range]
      exact isAffineOpen_opensRange _
    exact affine_rectangle F.hom D.obj.hom u hd
  unfold W at eq
  rw [← eq]
  exact subsingleton_cohomologyOn_sup_succ _ 1
    (subsingleton_cohomologyOn_succ_of_isAffineOpen _ huv 0)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen _ hu 1)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen _ hv 1)

theorem product_span (A B : F.left.Opens) (ha : IsAffineOpen A) (hb : IsAffineOpen B)
    (hc : IsAffineOpen (A ⊓ B)) (e : A ⊔ B = ⊤)
    (y : Cohomology (𝟙_ (F ⊗ D.obj).left.Modules) 2) :
    ∃ P : Patch F, (P.grid (fst F D.obj) D (snd F D.obj)).boundary _
      (P.sectionValue (fst F D.obj) (snd F D.obj)) = y := by
  let f := fst F D.obj
  let g := snd F D.obj
  let P : Patch F := ⟨A, B, e, 0⟩
  let C := P.grid f D g
  obtain ⟨z, rfl⟩ := outer_span _ C.U C.V C.outer
    (vertical_vanishing F D A ha) (vertical_vanishing F D B hb) y
  have sq : IsPullback f.left g.left F.hom (D.curve ↘ Spec (.of k)) :=
    IsPullback.of_hasPullback F.hom D.obj.hom
  obtain ⟨b, rfl⟩ := inner_span D f.left g.left F.hom sq _ hc C.A C.B C.inner.ge
    (P.in_left f g) (P.in_right f g) rfl rfl z
  exact ⟨⟨A, B, e, b⟩, rfl⟩

end Binary

end Surfaces.Eff
