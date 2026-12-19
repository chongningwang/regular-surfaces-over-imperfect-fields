/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Projective.SupportingPowers

/-! # A section generating a supporting bundle along the exceptional curve -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.LinearSystem

universe u

variable {X : Scheme.{u}}

variable (I : X.IdealSheafData) (L : InvertibleSheaf X)

/-- For a line bundle trivial on the closed subscheme, the tensor quotient
identifies with its structure sheaf pushed forward to X. -/
theorem quotient_iso (triv : mk ((InvertibleSheaf.pullback I.subschemeι).obj L) = 1) :
    Nonempty (L.obj ⊗ I.pushforwardSubscheme ≅ I.pushforwardSubscheme) := by
  obtain ⟨e⟩ := mk_eq_one_iff.mp triv
  let E := (InvertibleSheaf.toFixedRankOne X).obj L
  have hE : E.obj.obj = L.obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  rw [← hE]
  refine ⟨I.tensorPushforwardSubschemeIso E.obj ≪≫ (pushforward I.subschemeι).mapIso ?_⟩
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj, hE, ← InvertibleSheaf.pullback_obj_obj]
  exact e

/-- A lift of the unit is nonvanishing along the whole closed subscheme. -/
theorem unit_lift (φ : L.obj ⟶ I.pushforwardSubscheme) (s : Γ(L.obj, ⊤))
    (eq : φ.app ⊤ s = I.toPushforwardSubscheme.app ⊤ (1 : Γ(X, ⊤))) :
    (I.support : Set X) ⊆ L.obj.nonvanishingLocus s := by
  rw [← I.range_subschemeι]
  rintro _ ⟨y, rfl⟩
  obtain ⟨U, t, hx⟩ := exists_mem_trivialization L.obj (I.subschemeι y)
  let i : U ⟶ ⊤ := homOfLE le_top
  have gen := (nonvanishingLocus_trivializationGenerator t).ge
  obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus gen (L.obj.presheaf.map i.op s)
  have he := (PresheafOfModules.naturality_apply φ.val i.op s).symm
  change I.pushforwardSubscheme.presheaf.map i.op (φ.app ⊤ s) =
    φ.app U (L.obj.presheaf.map i.op s) at he
  rw [eq, ← hr] at he
  dsimp only at he
  rw [Hom.app_smul] at he
  let z : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U) := φ.app U (trivializationGenerator L.obj t)
  have one : I.subschemeι.app U r * z = 1 := by
    have e := (PresheafOfModules.naturality_apply I.toPushforwardSubscheme.val i.op
      (1 : Γ(X, ⊤))).trans he
    rw [I.toPushforwardSubscheme_def] at e
    exact (show I.subschemeι.app U r * z = I.subschemeι.app U (X.presheaf.map i.op 1)
      from e.symm).trans (by rw [map_one, map_one])
  have hy : y ∈ I.subscheme.basicOpen (I.subschemeι.app U r) := by
    have h : y ∈ I.subscheme.basicOpen (I.subschemeι.app U r * z) := by
      rw [one, Scheme.basicOpen_one]
      exact hx
    rw [Scheme.basicOpen_mul] at h
    exact h.1
  rw [← Scheme.preimage_basicOpen, basicOpen_eq_inf_nonvanishingLocus i s gen hr] at hy
  exact hy.2

theorem lifting_section (triv : mk ((InvertibleSheaf.pullback I.subschemeι).obj L) = 1)
    (sur : Function.Surjective (Scheme.Modules.Hom.app
      ((ρ_ L.obj).inv ≫ L.obj ◁ I.toPushforwardSubscheme) ⊤)) :
    ∃ s : Γ(L.obj, ⊤), (I.support : Set X) ⊆ L.obj.nonvanishingLocus s := by
  obtain ⟨e⟩ := quotient_iso I L triv
  obtain ⟨t, ht⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).2
    (I.toPushforwardSubscheme.app ⊤ (1 : Γ(X, ⊤)))
  obtain ⟨s, rfl⟩ := sur t
  exact ⟨s, unit_lift I L (((ρ_ L.obj).inv ≫ L.obj ◁ I.toPushforwardSubscheme) ≫ e.hom) s ht⟩

end Surfaces.Red.LinearSystem
