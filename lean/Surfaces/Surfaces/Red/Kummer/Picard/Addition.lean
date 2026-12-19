/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH

/-! # Addition of torsor classes by an equivariant pairing -/

public section
noncomputable section

open CategoryTheory CategoryTheory.Sheaf Limits

namespace Surfaces.Red.Kummer

universe u v w t

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

open NonabelianH1

private theorem app_add {A F : Sheaf J AddCommGrpCat.{w}} (a b : A ⟶ F)
    (U : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf J).obj A).obj.obj U) :
    ((abelianSheafToGrpSheaf J).map (a + b)).hom.app U g =
      ((abelianSheafToGrpSheaf J).map a).hom.app U g *
      ((abelianSheafToGrpSheaf J).map b).hom.app U g := by
  obtain ⟨x, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A U).surjective g
  simp only [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv, ← map_mul]
  rfl

variable
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{t} (Sheaf J AddCommGrpCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{w})]
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  (F : Sheaf J AddCommGrpCat.{w})
  (P Q R : Torsor ((abelianSheafToGrpSheaf J).obj F))

/-- A pairing which multiplies the two scalars adds the two classes in H¹. -/
theorem add_of_pairing
    (m : ∀ U, P.sheaf.obj.obj U → Q.sheaf.obj.obj U → R.sheaf.obj.obj U)
    (res : ∀ {U V} (f : U ⟶ V) x y,
      R.sheaf.obj.map f (m U x y) = m V (P.sheaf.obj.map f x) (Q.sheaf.obj.map f y))
    (act : ∀ U (a b : ((abelianSheafToGrpSheaf J).obj F).obj.obj U) x y,
      m U (a • x) (b • y) = (a * b) • m U x y) :
    equivSheafH F (mk R) = equivSheafH F (mk P) + equivSheafH F (mk Q) := by
  let i : F ⟶ F ⊞ F := biprod.inl
  let j : F ⟶ F ⊞ F := biprod.inr
  let a : F ⊞ F ⟶ F := biprod.fst
  let b : F ⊞ F ⟶ F := biprod.snd
  let z := H.map i 1 (equivSheafH F (mk P)) + H.map j 1 (equivSheafH F (mk Q))
  obtain ⟨c, hc⟩ := (equivSheafH (F ⊞ F)).surjective z
  obtain ⟨T, rfl⟩ := mk_surjective c
  have hz (x : H F 1) : H.map (0 : F ⟶ F) 1 x = 0 := by
    simpa using (H.map_add_apply (𝟙 F) 0 x).symm
  have ha : map ((abelianSheafToGrpSheaf J).map a) (mk T) = mk P := by
    apply (equivSheafH F).injective
    rw [equivSheafH_map, hc]
    simp [z, ← H.map_comp_apply, i, j, a, hz]
  have hb : map ((abelianSheafToGrpSheaf J).map b) (mk T) = mk Q := by
    apply (equivSheafH F).injective
    rw [equivSheafH_map, hc]
    simp [z, ← H.map_comp_apply, i, j, b, hz]
  obtain ⟨p, hp⟩ := map_mk_eq_mk_iff.mp ha
  obtain ⟨q, hq⟩ := map_mk_eq_mk_iff.mp hb
  have hab : map ((abelianSheafToGrpSheaf J).map (a + b)) (mk T) = mk R := by
    refine map_mk_eq_mk ⟨{
      app := fun U ↦ ↾fun x ↦ m U (p.hom.app U x) (q.hom.app U x)
      naturality := ?_ }⟩ ?_
    · intro U V f
      ext x
      exact (congrArg₂ (m V) (ConcreteCategory.congr_hom (p.hom.naturality f) x)
        (ConcreteCategory.congr_hom (q.hom.naturality f) x)).trans (res f _ _).symm
    · intro U g x
      change m U (p.hom.app U _) (q.hom.app U _) = _ • m U _ _
      rw [hp, hq, act, app_add]
  rw [← hab, equivSheafH_map, H.map_add_apply, ← equivSheafH_map, ← equivSheafH_map, ha, hb]

end Surfaces.Red.Kummer
