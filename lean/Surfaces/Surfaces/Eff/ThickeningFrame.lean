/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Pencil

/-! # Detecting a frame on a thickening

A linear map of direct images taking a section to the unit detects
a frame whenever the two closed subschemes have the same support.
This avoids any smoothness assumption on the prime divisor.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules MonoidalCategory

variable {X : Scheme.{u}} {I J : X.IdealSheafData}

theorem pushed_frame (same : I.support = J.support) (M : InvertibleSheaf I.subscheme)
    (φ : (pushforward I.subschemeι).obj M.obj ⟶ J.pushforwardSubscheme)
    (s : Γ((pushforward I.subschemeι).obj M.obj, ⊤))
    (eq : φ.app ⊤ s = J.toPushforwardSubscheme.app ⊤ (1 : Γ(X, ⊤))) : mk M = 1 := by
  let t : Γ(M.obj, ⊤) := s
  apply frame_trivial M (s := t)
  intro x _
  obtain ⟨V, hx, -, b, gen⟩ := affine_frame M x
  obtain ⟨W, hw, ew⟩ := I.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
  have hwx : I.subschemeι x ∈ (⟨W, hw⟩ : X.Opens) :=
    show x ∈ I.subschemeι ⁻¹' W from ew.symm ▸ hx
  obtain ⟨U, aff, hxU, le⟩ := exists_isAffineOpen_mem_and_subset hwx
  have sub : I.subschemeι ⁻¹ᵁ U ≤ V := fun z hz ↦ show z ∈ (V : Set _) from
    ew ▸ (show z ∈ I.subschemeι ⁻¹' W from le hz)
  let i : U ⟶ ⊤ := homOfLE le_top
  let a : I.subschemeι ⁻¹ᵁ U ⟶ ⊤ := homOfLE le_top
  let g := M.obj.presheaf.map (homOfLE sub).op b
  have hg : Generates M g := gen.restrict _
  obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus hg (M.obj.presheaf.map a.op t)
  obtain ⟨u, hu⟩ := I.subschemeι_app_surjective ⟨U, aff⟩ r
  change I.subschemeι.app U u = r at hu
  rw [← hu] at hr
  let v : Γ((pushforward I.subschemeι).obj M.obj, U) := g
  have rep : u • v = ((pushforward I.subschemeι).obj M.obj).presheaf.map i.op s := hr
  have e := (PresheafOfModules.naturality_apply φ.val i.op s).symm
  change J.pushforwardSubscheme.presheaf.map i.op (φ.app ⊤ s) =
    φ.app U (((pushforward I.subschemeι).obj M.obj).presheaf.map i.op s) at e
  rw [eq, ← rep] at e
  dsimp only at e
  rw [Hom.app_smul] at e
  let z : Γ(J.subscheme, J.subschemeι ⁻¹ᵁ U) := φ.app U v
  have one : J.subschemeι.app U u * z = 1 := by
    have h := (PresheafOfModules.naturality_apply J.toPushforwardSubscheme.val i.op
      (1 : Γ(X, ⊤))).trans e
    rw [J.toPushforwardSubscheme_def] at h
    exact (show J.subschemeι.app U u * z = J.subschemeι.app U (X.presheaf.map i.op 1)
      from h.symm).trans (by rw [map_one, map_one])
  obtain ⟨y, hy⟩ : I.subschemeι x ∈ Set.range J.subschemeι := by
    rw [J.range_subschemeι, ← same, ← I.range_subschemeι]
    exact Set.mem_range_self x
  have mem : y ∈ J.subscheme.basicOpen (J.subschemeι.app U u * z) := by
    rw [one, Scheme.basicOpen_one]
    exact show J.subschemeι y ∈ U from hy.symm ▸ hxU
  rw [Scheme.basicOpen_mul, ← Scheme.preimage_basicOpen] at mem
  have mm : x ∈ I.subschemeι ⁻¹ᵁ X.basicOpen u :=
    show I.subschemeι x ∈ X.basicOpen u from hy ▸ (show J.subschemeι y ∈ X.basicOpen u from mem.1)
  rw [Scheme.preimage_basicOpen, basicOpen_eq_inf_nonvanishingLocus a t hg hr] at mm
  exact mm.2

theorem pushed_restriction (I : X.IdealSheafData) (L : InvertibleSheaf X) :
    Nonempty (L.obj ⊗ I.pushforwardSubscheme ≅ (pushforward I.subschemeι).obj
      ((InvertibleSheaf.pullback I.subschemeι).obj L).obj) := by
  let E := (InvertibleSheaf.toFixedRankOne X).obj L
  have hE : E.obj.obj = L.obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  refine ⟨?_⟩
  rw [InvertibleSheaf.pullback_obj_obj, ← hE]
  have e := I.tensorPushforwardSubschemeIso E.obj
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at e
  exact e

theorem trivial_extension (same : I.support = J.support) (L : InvertibleSheaf X)
    (triv : pullback J.subschemeι (mk L) = 1)
    (φ : L.obj ⊗ I.pushforwardSubscheme ⟶ L.obj ⊗ J.pushforwardSubscheme)
    (sur : Function.Surjective ⇑(φ.app ⊤)) : pullback I.subschemeι (mk L) = 1 := by
  rw [pullback_mk] at triv ⊢
  obtain ⟨e⟩ := pushed_restriction I L
  obtain ⟨a⟩ := LinearSystem.quotient_iso J L triv
  let f := e.inv ≫ φ ≫ a.hom
  have fs : Function.Surjective ⇑(f.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (a.hom.app ⊤)).2.comp
      (sur.comp (ConcreteCategory.bijective_of_isIso (e.inv.app ⊤)).2)
  obtain ⟨s, eq⟩ := fs (J.toPushforwardSubscheme.app ⊤ (1 : Γ(X, ⊤)))
  exact pushed_frame same _ f s eq

end Surfaces.Eff
