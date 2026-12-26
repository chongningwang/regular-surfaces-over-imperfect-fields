/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.LineFrame

/-! # Gluing frames over the locus where a second line admits a generator -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red

namespace Surfaces.Eff.LineFrame

universe u

open Scheme Scheme.Modules Opposite

variable {X Y Z T : Scheme.{u}} {L : InvertibleSheaf X} {K : InvertibleSheaf Y}
  {q : T ⟶ X} {x : T ⟶ Y}

private def framed (K : InvertibleSheaf Y) (x : T ⟶ Y) (q : T ⟶ X) :
    Sieve (Over.mk q) where
  arrows _ f := Nonempty (LineFrame K (f.left ≫ x))
  downward_closed := by
    rintro _ _ f ⟨e⟩ g
    exact ⟨e.res g.left (Category.assoc _ _ _).symm⟩

private theorem framed_mem (K : InvertibleSheaf Y) (x : T ⟶ Y) (q : T ⟶ X) :
    framed K x q ∈ (fpqcTopology.over X) (Over.mk q) := by
  have h := coversTop_frameSheaf K.obj (hJ := le_refl fpqcTopology)
    zariskiTopology_le_fpqcTopology (Over.mk x)
  rw [GrothendieckTopology.mem_over_iff] at h ⊢
  refine fpqcTopology.superset_covering ?_ h
  intro W f hf
  rw [Sieve.overEquiv_iff] at hf ⊢
  obtain ⟨⟨U, ⟨e⟩⟩, ⟨g⟩⟩ := hf
  exact ⟨(frameSheaf K.obj (le_refl fpqcTopology)).obj.map g.op e⟩

theorem ext_local (K : InvertibleSheaf Y) (x : T ⟶ Y) {e f : LineFrame L q}
    (eq : ∀ {W : Scheme.{u}} (a : W ⟶ T) (_ : LineFrame K (a ≫ x)),
      e.res a rfl = f.res a rfl) : e = f := by
  have sheaf := (isSheaf_iff_isSheaf_of_type _ _).mp
    (frameSheaf L.obj (le_refl fpqcTopology)).property
  apply (sheaf _ (framed_mem K x q)).isSeparatedFor.ext
  rintro W a ⟨c⟩
  have r (w : W.left ⟶ X) (h : a.left ≫ q = w) : e.res a.left h = f.res a.left h := by
    subst w
    exact eq a.left c
  exact r _ (Over.w a)

/-- An assignment defined wherever K has a frame glues if it respects
restriction and is independent of that frame. -/
theorem glue (K : InvertibleSheaf Y) (q : Y ⟶ X)
    (F : ∀ {T : Scheme.{u}} (a : T ⟶ Y) {w : T ⟶ X}, a ≫ q = w →
      LineFrame K a → LineFrame L w)
    (nat : ∀ {T W : Scheme.{u}} (a : T ⟶ Y) (s : W ⟶ T)
      {w : T ⟶ X} {v : W ⟶ X} {b : W ⟶ Y} (_hab : s ≫ a = b)
      (ha : a ≫ q = w) (hb : b ≫ q = v)
      (hs : s ≫ w = v) (c : LineFrame K a) (c' : LineFrame K b),
      (F a ha c).res s hs = F b hb c') :
    ∃ e : LineFrame L q, ∀ {T : Scheme.{u}} (a : T ⟶ Y) {w : T ⟶ X}
      (ha : a ≫ q = w) (c : LineFrame K a), e.res a ha = F a ha c := by
  let S := framed K (𝟙 Y) q
  have get {T : Over X} (a : T ⟶ Over.mk q) (ha : S a) : Nonempty (LineFrame K a.left) := by
    change Nonempty (LineFrame K (a.left ≫ 𝟙 Y)) at ha
    exact ⟨ha.some.res (𝟙 _) (by rw [Category.id_comp]; exact Category.comp_id _)⟩
  let P := (frameSheaf L.obj (le_refl fpqcTopology)).obj
  let g : Presieve.FamilyOfElements P S.arrows :=
    fun _ a ha ↦ F a.left (Over.w a) (get a ha).some
  have hg : g.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro T W a s ha
    exact (nat a.left s.left rfl (Over.w a) (Over.w (s ≫ a)) (Over.w s) _ _).symm
  have sheaf := (isSheaf_iff_isSheaf_of_type _ _).mp
    (frameSheaf L.obj (le_refl fpqcTopology)).property
  obtain ⟨e, he, -⟩ := sheaf _ (framed_mem K (𝟙 Y) q) g hg
  refine ⟨e, ?_⟩
  intro T a w ha c
  let f : Over.mk w ⟶ Over.mk q := Over.homMk a ha
  have hf : S f := ⟨c.res (𝟙 T) ((Category.id_comp a).trans (Category.comp_id a).symm)⟩
  have r := he f hf
  change res e a ha = F a ha (get f hf).some at r
  rw [r]
  have same := nat a (𝟙 T) (Category.id_comp a) ha ha (Category.id_comp _)
    (get f hf).some c
  simpa using same

end Surfaces.Eff.LineFrame
