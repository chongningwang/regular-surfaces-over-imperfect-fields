/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FrameTensor

/-! # Tensor products of frames commute with change of test scheme
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme Scheme.Modules Opposite MonoidalCategory

noncomputable section

variable {X Y Z T : Scheme.{u}} {L M : InvertibleSheaf X}
  {q : Y ⟶ X} {t : T ⟶ X} {z : Z ⟶ X}

namespace LineFrame

open CategoryTheory.Functor.OplaxMonoidal TauCeti.AlgebraicGeometry.Descent

@[reassoc]
theorem comp_res (e : LineFrame L q) (s : T ⟶ Y) :
    (pullbackComp s q).hom.app (𝟙_ X.Modules) ≫ (iso (e.res s rfl)).hom =
    (Modules.pullback s).map (iso e).hom ≫ (pullbackComp s q).hom.app L.obj := by
  unfold iso res
  rw [frameSheafObjEquiv_map_hom, modulesPseudofunctor_pullHom]
  let A := 𝟙_ X.Modules
  let c := pullbackComp s q
  change c.hom.app A ≫ 𝟙 _ ≫ c.inv.app A ≫
    (Modules.pullback s).map (iso e).hom ≫ c.hom.app L.obj ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id, Iso.hom_inv_id_app_assoc]
  rfl

@[reassoc]
theorem comp_pair (s : T ⟶ Y) :
    (pullbackComp s q).hom.app (L.tensorProduct M).obj ≫ (pair L M (s ≫ q)).hom =
    (Modules.pullback s).map (pair L M q).hom ≫
      δ (Modules.pullback s) ((Modules.pullback q).obj L.obj) ((Modules.pullback q).obj M.obj) ≫
      ((pullbackComp s q).hom.app L.obj ⊗ₘ (pullbackComp s q).hom.app M.obj) := by
  have h := (pullbackComp s q).hom.naturality (L.tensorProductObjIso M).hom
  simp only [CategoryTheory.Functor.comp_map] at h
  simp only [pair, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, asIso_hom,
    CategoryTheory.Functor.map_comp, Category.assoc, ← reassoc_of% h, pullbackComp_hom_app_comp_δ]

@[reassoc]
theorem comp_split (s : T ⟶ Y) :
    (pullbackComp s q).hom.app (𝟙_ X.Modules) ≫ (split (s ≫ q)).hom =
    (Modules.pullback s).map (split q).hom ≫
      δ (Modules.pullback s) ((Modules.pullback q).obj (𝟙_ X.Modules))
        ((Modules.pullback q).obj (𝟙_ X.Modules)) ≫
      ((pullbackComp s q).hom.app (𝟙_ X.Modules) ⊗ₘ
        (pullbackComp s q).hom.app (𝟙_ X.Modules)) := by
  have h := (pullbackComp s q).hom.naturality (λ_ (𝟙_ X.Modules)).inv
  simp only [CategoryTheory.Functor.comp_map] at h
  simp only [split, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, asIso_hom, Iso.symm_hom,
    CategoryTheory.Functor.map_comp, Category.assoc, ← reassoc_of% h, pullbackComp_hom_app_comp_δ]

theorem res_tensor (e : LineFrame L q) (f : LineFrame M q) (s : T ⟶ Y) (w : s ≫ q = t) :
    (tensor e f).res s w = tensor (e.res s w) (f.res s w) := by
  subst t
  apply iso.injective
  apply Iso.ext
  rw [← cancel_mono (pair L M (s ≫ q)).hom, tensor_pair,
    ← cancel_epi ((pullbackComp s q).hom.app (𝟙_ X.Modules)), comp_res_assoc, comp_pair,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp, tensor_pair,
    CategoryTheory.Functor.map_comp, Category.assoc, ← δ_natural_assoc, comp_split_assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, comp_res, comp_res]

end LineFrame

end

end Surfaces.Eff
