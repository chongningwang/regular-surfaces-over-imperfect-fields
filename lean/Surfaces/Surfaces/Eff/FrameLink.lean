/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteCanonicalCharacter

/-! # Pulling an identification of lines back to all test schemes -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory
open Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry.Descent

namespace Surfaces.Eff.LineFrame

universe u

variable {X Y T W : Scheme.{u}} {K : InvertibleSheaf Y} {L : InvertibleSheaf X}
  {q : Y ⟶ X}

section

variable {Z U : Scheme.{u}} {M : X.Modules} {N : Y.Modules} {P : Z.Modules}
  {f : U ⟶ X} {g : U ⟶ Y} {i : U ⟶ Z}

def restrictMap (e : (pullback f).obj M ⟶ (pullback g).obj N) (a : T ⟶ U)
    (b : T ⟶ X) (c : T ⟶ Y) (h : a ≫ f = b) (j : a ≫ g = c) :
    (pullback b).obj M ⟶ (pullback c).obj N :=
  pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := f) (f₂ := g) e a b c h j

theorem restrict_comp (e : (pullback f).obj M ⟶ (pullback g).obj N)
    (d : (pullback g).obj N ⟶ (pullback i).obj P) (a : T ⟶ U)
    (b : T ⟶ X) (c : T ⟶ Y) (r : T ⟶ Z) (h : a ≫ f = b) (j : a ≫ g = c) (l : a ≫ i = r) :
    restrictMap (e ≫ d) a b r h l = restrictMap e a b c h j ≫ restrictMap d a c r j l :=
  Pseudofunctor.pullHom_comp (F := modulesPseudofunctor) (M₁ := M) (M₂ := N) (M₃ := P)
    (f₁ := f) (f₂ := g) (f₃ := i) e d a b c r h j l

theorem restrict_twice (e : (pullback f).obj M ⟶ (pullback g).obj N) (a : T ⟶ U)
    (b : T ⟶ X) (c : T ⟶ Y) (s : W ⟶ T) (v : W ⟶ X) (w : W ⟶ Y)
    (h : a ≫ f = b) (j : a ≫ g = c) (l : s ≫ b = v) (m : s ≫ c = w) :
    restrictMap (restrictMap e a b c h j) s v w l m =
      restrictMap e (s ≫ a) v w (by rw [Category.assoc, h, l]) (by rw [Category.assoc, j, m]) :=
  pullHom_pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := f) (f₂ := g)
    e a b c s v w h j l m

instance restrict_iso (e : (pullback f).obj M ⟶ (pullback g).obj N) [he : IsIso e] (a : T ⟶ U)
    (b : T ⟶ X) (c : T ⟶ Y) (h : a ≫ f = b) (j : a ≫ g = c) :
    IsIso (restrictMap e a b c h j) :=
  @isIso_pullHom _ _ modulesPseudofunctor X Y M N U f g e he T a b c h j

end

abbrev Link (K : InvertibleSheaf Y) (q : Y ⟶ X) (L : InvertibleSheaf X) :=
  (pullback (𝟙 Y)).obj K.obj ≅ (pullback q).obj L.obj

def unitLink (q : Y ⟶ X) : (pullback q).obj (𝟙_ X.Modules) ≅
    (pullback (𝟙 Y)).obj (𝟙_ Y.Modules) :=
  pullbackObjUnitIso q ≪≫ (pullbackObjUnitIso (𝟙 Y)).symm

variable (i : Link K q L) (a : T ⟶ Y) {w : T ⟶ X} (h : a ≫ q = w)

def along (i : Link K q L) (a : T ⟶ Y) {w : T ⟶ X} (h : a ≫ q = w) :
    LineFrame K a ≃ LineFrame L w :=
  let u := asIso (restrictMap (unitLink q).hom a w a h (Category.comp_id _))
  let v := asIso (restrictMap i.hom a a w (Category.comp_id _) h)
  iso.trans ((Iso.isoCongr u.symm v).trans iso.symm)

theorem along_hom (e : LineFrame K a) :
    (iso (along i a h e)).hom =
      restrictMap (unitLink q).hom a w a h (Category.comp_id _) ≫
      (iso e).hom ≫ restrictMap i.hom a a w (Category.comp_id _) h := by
  simp only [along, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem along_scale (r : Γ(T, ⊤)ˣ) (e : LineFrame K a) :
    along i a h (scale r e) = scale r (along i a h e) := by
  apply iso.injective
  apply Iso.ext
  rw [along_hom, iso_scale, iso_scale, along_hom, Category.assoc,
    ← globalSectionsSmul_naturality_assoc]

theorem res_hom (e : LineFrame K a) (s : W ⟶ T) {b : W ⟶ Y} (hs : s ≫ a = b) :
    (iso (e.res s hs)).hom =
      restrictMap (iso e).hom s b b hs hs :=
  frameSheafObjEquiv_map_hom K.obj (hJ := le_refl Scheme.fpqcTopology)
    (Over.homMk s hs : Over.mk b ⟶ Over.mk a) e

theorem along_res (s : W ⟶ T) {v : W ⟶ X} (hb : (s ≫ a) ≫ q = v) (hs : s ≫ w = v)
    (e : LineFrame K a) :
    (along i a h e).res s hs = along i (s ≫ a) hb (e.res s rfl) := by
  apply iso.injective
  apply Iso.ext
  rw [res_hom, along_hom, along_hom, res_hom,
    restrict_comp _ _ s v (s ≫ a) v hs rfl hs,
    restrict_comp _ _ s (s ≫ a) (s ≫ a) v rfl rfl hs,
    restrict_twice, restrict_twice]

end Surfaces.Eff.LineFrame
