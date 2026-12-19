/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Descent.Units
public import TauCeti.CategoryTheory.Sites.Over
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.AlgebraicGeometry.Cover.Sigma

/-! # Combining local sections into a single affine cover -/

public section
noncomputable section

open CategoryTheory Opposite MonoidalCategory PresheafOfGroups
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Pseudofunctor.LocallyDiscreteOpToCat

namespace Surfaces.Red.Kummer

universe u


open CategoryTheory.Limits CategoryTheory.Sheaf

variable {S : Scheme.{u}} (P : Torsor (scalars S))

private theorem sigma_lift {I : Type u} (X : I → Scheme.{u}) (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    (h : Presieve.IsSheaf zariskiTopology F) (s : ∀ i, F.obj (op (X i))) :
    ∃ x : F.obj (op (∐ X)), ∀ i, F.map (Sigma.ι X i).op x = s i := by
  have : PreservesLimitsOfShape (Discrete I) F :=
    preservesLimitsOfShape_discrete_of_isSheaf_zariskiTopology h
  have : PreservesLimitsOfShape (Discrete I)ᵒᵖ F :=
    preservesLimitsOfShape_of_equiv (Discrete.opposite I).symm F
  let l := isLimitOfPreserves F (coproductIsCoproduct X).op
  obtain ⟨x, hx, -⟩ := (Types.isLimit_iff _).mp ⟨l⟩ (fun j ↦ s j.unop.as) (by
    rintro ⟨i⟩ ⟨j⟩ ⟨f : j ⟶ i⟩
    have hji : j = i := Discrete.ext (Discrete.eq_of_hom f)
    subst j
    have : f = 𝟙 _ := Subsingleton.elim _ _
    subst f
    simp)
  exact ⟨x, fun i ↦ hx (op ⟨i⟩)⟩

theorem sigma_section {I : Type u} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (s : ∀ i, P.sheaf.obj.obj (op (Over.mk (f i)))) :
    Nonempty (P.sheaf.obj.obj (op (Over.mk (Sigma.desc f)))) := by
  have h : Presieve.IsSheaf zariskiTopology (Over.sigmaPresheaf P.sheaf.obj) := by
    have hy : Presieve.IsSheaf zariskiTopology (yoneda.obj S) :=
      GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
    rw [← Over.isSheaf_over_iff_isSheaf_sigmaPresheaf _ hy]
    exact Presieve.isSheaf_of_le _ (fun _ _ h ↦ zariskiTopology_le_etaleTopology _ h)
      ((isSheaf_iff_isSheaf_of_type _ _).mp P.sheaf.property)
  obtain ⟨⟨g, x⟩, hx⟩ := sigma_lift X _ h (fun i ↦ ⟨f i, s i⟩)
  have hg : g = Sigma.desc f := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc]
    exact congrArg Sigma.fst (hx i)
  subst g
  exact ⟨x⟩

/-- A units torsor over an affine scheme has a section over a single surjective
étale map from an affine scheme. -/
theorem affine_section [CompactSpace S] :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ S), IsAffine Y ∧ Etale g ∧ Surjective g ∧
      Nonempty (P.sheaf.obj.obj (op (Over.mk g))) := by
  obtain ⟨𝒰, aff, h⟩ := affine_sections P
  have ho (i : 𝒰.I₀) : IsOpen (Set.range (𝒰.f i)) :=
    (𝒰.f i).isOpenMap.isOpen_range
  have hc : Set.univ ⊆ ⋃ i, Set.range (𝒰.f i) := by
    intro x _
    obtain ⟨i, y, hy⟩ := ((presieve₀_mem_precoverage_iff (P := @Etale) _).mp 𝒰.mem₀).1 x
    exact Set.mem_iUnion.mpr ⟨i, y, hy⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ ho hc
  let X (i : t) := 𝒰.X i.val
  let f (i : t) : X i ⟶ S := 𝒰.f i.val
  have : ∀ i, IsAffine (X i) := fun i ↦ aff i
  refine ⟨∐ X, Sigma.desc f, inferInstance, ?_, ?_, sigma_section P f (fun i ↦ (h i).some)⟩
  · have : IsZariskiLocalAtSource @Etale.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Etale)
    exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale)
      (fun i ↦ inferInstanceAs (Etale (𝒰.f i.val)))
  · constructor
    intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
    obtain ⟨hi, y, hy⟩ := Set.mem_iUnion.mp hi
    refine ⟨Sigma.ι X ⟨i, hi⟩ y, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
    exact hy

/-- Present the cover of an affine base by a single ring homomorphism. -/
theorem spec_section {R : CommRingCat.{u}} (Q : Torsor (scalars (Spec R))) :
    ∃ (B : CommRingCat.{u}) (φ : R ⟶ B), Etale (Spec.map φ) ∧ Surjective (Spec.map φ) ∧
      Nonempty (Q.sheaf.obj.obj (op (Over.mk (Spec.map φ)))) := by
  obtain ⟨Y, g, ha, he, hs, ⟨s⟩⟩ := affine_section Q
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (Y.isoSpec.inv ≫ g)
  refine ⟨_, φ, ?_, ?_, ?_⟩
  · rw [hφ]
    infer_instance
  · rw [hφ]
    infer_instance
  · let a : Over.mk (Spec.map φ) ⟶ Over.mk g := Over.homMk Y.isoSpec.inv hφ.symm
    exact ⟨Q.sheaf.obj.map a.op s⟩

end Surfaces.Red.Kummer
