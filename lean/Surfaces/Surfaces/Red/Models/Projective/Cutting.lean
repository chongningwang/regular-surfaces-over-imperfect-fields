/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Projective.Restriction

/-! # Adding an effective divisor to a section -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.LinearSystem

universe u

variable {X : Scheme.{u}}

variable {M N : X.Modules} [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]

/-- A morphism of line bundles cannot remove a zero of a section. -/
theorem locus_le (f : M ⟶ N) (s : Γ(M, ⊤)) :
    N.nonvanishingLocus (f.app ⊤ s) ≤ M.nonvanishingLocus s := by
  intro x hx
  obtain ⟨U, t, hu⟩ := exists_mem_trivialization M x
  let i : U ⟶ ⊤ := homOfLE le_top
  have gen := (nonvanishingLocus_trivializationGenerator t).ge
  obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus gen (M.presheaf.map i.op s)
  have e : f.app U (M.presheaf.map i.op s) = N.presheaf.map i.op (f.app ⊤ s) :=
    PresheafOfModules.naturality_apply f.val i.op s
  have h : x ∈ N.nonvanishingLocus (N.presheaf.map i.op (f.app ⊤ s)) := by
    rw [nonvanishingLocus_map]
    exact ⟨hu, hx⟩
  dsimp only at hr
  rw [← e, ← hr, Hom.app_smul, nonvanishingLocus_smul,
    basicOpen_eq_inf_nonvanishingLocus i s gen hr] at h
  exact h.1.2

theorem locus_of_local_surj (f : M ⟶ N) (s : Γ(M, ⊤)) (x : X)
    (hx : x ∈ M.nonvanishingLocus s) (U : X.Opens) (hu : x ∈ U)
    (sur : ∀ V : X.Opens, V ≤ U → Function.Surjective (f.app V)) :
    x ∈ N.nonvanishingLocus (f.app ⊤ s) := by
  obtain ⟨V, t, hv⟩ := exists_mem_trivialization N x
  let W := V ⊓ U ⊓ M.nonvanishingLocus s
  have h : x ∈ W := ⟨⟨hv, hu⟩, hx⟩
  let i : W ⟶ ⊤ := homOfLE le_top
  let j : W ⟶ V := homOfLE (inf_le_left.trans inf_le_left)
  obtain ⟨z, hz⟩ := sur W (inf_le_left.trans inf_le_right)
    (N.presheaf.map j.op (N.trivializationGenerator t))
  have gen : W ≤ M.nonvanishingLocus (M.presheaf.map i.op s) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl inf_le_right
  obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus gen z
  have e : f.app W (M.presheaf.map i.op s) = N.presheaf.map i.op (f.app ⊤ s) :=
    PresheafOfModules.naturality_apply f.val i.op s
  have mem : x ∈ N.nonvanishingLocus (N.presheaf.map j.op (N.trivializationGenerator t)) := by
    rw [nonvanishingLocus_map, nonvanishingLocus_trivializationGenerator]
    exact ⟨h, hv⟩
  dsimp only at hr
  rw [← hz, ← hr, Hom.app_smul, e, nonvanishingLocus_smul, nonvanishingLocus_map] at mem
  exact mem.2.2

variable (I : X.IdealSheafData) (L : InvertibleSheaf X)

abbrev outside : X.Opens := ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩

abbrev inclusion : L.obj ⊗ I.sheaf ⟶ L.obj := L.obj ◁ I.sheafι ≫ (ρ_ L.obj).hom

set_option backward.isDefEq.respectTransparency false in
theorem inclusion_app {U : X.Opens} (t : Γ(I.sheaf, U)) (s : Γ(L.obj, U)) :
    (inclusion I L).app U (tmulRight L.obj t s) =
      (show Γ(X, U) from I.sheafι.app U t) • s := by
  let r : Γ(X, U) := I.sheafι.app U t
  change _ = r • s
  have eq : I.sheafι.app U t = r •
      (show Γ(𝟙_ X.Modules, U) from (1 : Γ(X, U))) := by
    rw [unit_smul_eq_mul]
    exact (mul_one r).symm
  erw [inclusion, Hom.comp_app, ConcreteCategory.comp_apply, whiskerLeft_app_tmulRight,
    eq, tmulRight_smul, Hom.app_smul, ← rightUnitor_inv_app_eq_tmulRight,
    ← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.inv_hom_id, Hom.id_app]
  rfl

theorem surj_outside (V : X.Opens) (le : V ≤ outside I) :
    Function.Surjective ((inclusion I L).app V) := by
  have empty : I.subschemeι ⁻¹ᵁ V = ⊥ := by
    apply bot_unique
    intro y hy
    exact (le hy (show I.subschemeι y ∈ (I.support : Set X) by
      rw [← I.range_subschemeι]
      exact ⟨y, rfl⟩)).elim
  have one : (1 : Γ(X, V)) ∈ I.sections V := by
    rw [I.mem_sections_iff, map_one]
    have : Subsingleton Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V) := by rw [empty]; infer_instance
    exact Subsingleton.elim _ _
  intro s
  refine ⟨tmulRight L.obj (I.sectionMk 1 one) s, ?_⟩
  rw [inclusion_app, I.sheafι_app_sectionMk]
  exact one_smul Γ(X, V) s

theorem avoids (eff : I.IsEffectiveCartier) (s : Γ(L.obj ⊗ I.sheaf, ⊤)) :
    L.obj.nonvanishingLocus ((inclusion I L).app ⊤ s) ≤ outside I := by
  have := eff.isInvertible_sheaf
  intro x hx hxI
  obtain ⟨U, t, hu⟩ := exists_mem_trivialization I.sheaf x
  let i : U ⟶ ⊤ := homOfLE le_top
  let e := I.sheaf.trivializationGenerator t
  have gen : U ≤ I.sheaf.nonvanishingLocus e :=
    (nonvanishingLocus_trivializationGenerator t).ge
  have bij := bijective_tmulRight L.obj e (fun W j ↦ by
    simpa only [Category.comp_id] using (le_nonvanishingLocus_iff e (𝟙 U)).mp gen W j)
  obtain ⟨a, ha⟩ := bij.2 ((L.obj ⊗ I.sheaf).presheaf.map i.op s)
  have eq : (inclusion I L).app U (tmulRight L.obj e a) =
      L.obj.presheaf.map i.op ((inclusion I L).app ⊤ s) :=
    (congrArg ((inclusion I L).app U) ha).trans
      (PresheafOfModules.naturality_apply (inclusion I L).val i.op s)
  have mem : x ∈ L.obj.nonvanishingLocus (L.obj.presheaf.map i.op
      ((inclusion I L).app ⊤ s)) := by
    rw [nonvanishingLocus_map]
    exact ⟨hu, hx⟩
  rw [← eq, inclusion_app, nonvanishingLocus_smul] at mem
  obtain ⟨y, rfl⟩ := (show x ∈ Set.range I.subschemeι by rwa [I.range_subschemeι])
  let r : Γ(X, U) := I.sheafι.app U e
  have h : y ∈ I.subschemeι ⁻¹ᵁ X.basicOpen r := mem.1
  have zero : I.subschemeι.app U r = 0 := I.mem_sections_iff.mp (I.sheafι_app_mem U e)
  rw [Scheme.preimage_basicOpen, zero, Scheme.basicOpen_zero] at h
  exact h

/-- Tensoring a section with the canonical section of a Cartier divisor
cuts its nonvanishing locus by the complement, preserving affineness. -/
theorem cut (eff : I.IsEffectiveCartier) (V : X.Opens) (aff : IsAffineOpen V)
    (mem : V ∈ Set.range ((L.tensorProduct eff.toInvertibleSheaf).obj.nonvanishingLocus
      (U := ⊤))) :
    ∃ s : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s = V ⊓ outside I ∧
      IsAffineOpen (L.obj.nonvanishingLocus s) := by
  let e : (L.tensorProduct eff.toInvertibleSheaf).obj ≅ L.obj ⊗ I.sheaf :=
    L.tensorProductObjIso eff.toInvertibleSheaf ≪≫
      whiskerLeftIso L.obj (eqToIso eff.toInvertibleSheaf_obj)
  have := (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso e
    (L.tensorProduct eff.toInvertibleSheaf).property
  rw [range_nonvanishingLocus_eq_of_iso e] at mem
  obtain ⟨t, ht⟩ := mem
  let s := (inclusion I L).app ⊤ t
  have sub : L.obj.nonvanishingLocus s ≤ V := (locus_le _ _).trans ht.le
  refine ⟨s, le_antisymm (le_inf sub (avoids I L eff t)) ?_, ?_⟩
  · rintro x ⟨hx, ho⟩
    exact locus_of_local_surj (inclusion I L) t x (ht.symm ▸ hx) _ ho (surj_outside I L)
  · have ha := aff.nonvanishingLocus (L.obj.presheaf.map V.leTop.op s)
    rwa [nonvanishingLocus_map, inf_eq_right.mpr sub] at ha

end Surfaces.Red.LinearSystem
