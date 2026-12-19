/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Picard.Frames
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Quasicoherent

/-! # Pairing frames by tensor product -/

public section
noncomputable section

open CategoryTheory Opposite MonoidalCategory Functor.OplaxMonoidal
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Pseudofunctor.LocallyDiscreteOpToCat

namespace Surfaces.Red.Kummer

universe u

variable {S T U : Scheme.{u}}

private def splitIso (f : T ⟶ S) {A M N : S.Modules} [M.IsQuasicoherent]
    (d : A ≅ M ⊗ N) :
    (pullback f).obj A ≅ (pullback f).obj M ⊗ (pullback f).obj N :=
  (pullback f).mapIso d ≪≫ asIso (δ (pullback f) M N)

private theorem split_comp (g : U ⟶ T) (f : T ⟶ S) {A M N : S.Modules}
    [M.IsQuasicoherent] (d : A ≅ M ⊗ N) :
    (pullbackComp g f).hom.app A ≫ (splitIso (g ≫ f) d).hom =
      (pullback g).map (splitIso f d).hom ≫ δ (pullback g) _ _ ≫
        ((pullbackComp g f).hom.app M ⊗ₘ (pullbackComp g f).hom.app N) := by
  simp only [splitIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Functor.map_comp,
    Category.assoc]
  rw [← (pullbackComp g f).hom.naturality_assoc, pullbackComp_hom_app_comp_δ]
  rfl

variable (L K : InvertibleSheaf S)

private abbrev d₀ (S : Scheme.{u}) := (λ_ (𝟙_ S.Modules)).symm

private abbrev d₁ := InvertibleSheaf.tensorProductObjIso L K

private def tensorIso (f : T ⟶ S)
    (x : (pullback f).obj (𝟙_ S.Modules) ≅ (pullback f).obj L.obj)
    (y : (pullback f).obj (𝟙_ S.Modules) ≅ (pullback f).obj K.obj) :
    (pullback f).obj (𝟙_ S.Modules) ≅ (pullback f).obj (L.tensorProduct K).obj :=
  splitIso f (d₀ S) ≪≫ (x ⊗ᵢ y) ≪≫ (splitIso f (d₁ L K)).symm

private theorem tensorIso_comp (g : U ⟶ T) (f : T ⟶ S)
    (x : (pullback f).obj (𝟙_ S.Modules) ≅ (pullback f).obj L.obj)
    (y : (pullback f).obj (𝟙_ S.Modules) ≅ (pullback f).obj K.obj)
    (x' : (pullback (g ≫ f)).obj (𝟙_ S.Modules) ≅ (pullback (g ≫ f)).obj L.obj)
    (y' : (pullback (g ≫ f)).obj (𝟙_ S.Modules) ≅ (pullback (g ≫ f)).obj K.obj)
    (hx : (pullbackComp g f).hom.app _ ≫ x'.hom =
      (pullback g).map x.hom ≫ (pullbackComp g f).hom.app _)
    (hy : (pullbackComp g f).hom.app _ ≫ y'.hom =
      (pullback g).map y.hom ≫ (pullbackComp g f).hom.app _) :
    (pullbackComp g f).hom.app _ ≫ (tensorIso L K (g ≫ f) x' y').hom =
      (pullback g).map (tensorIso L K f x y).hom ≫ (pullbackComp g f).hom.app _ := by
  apply (cancel_mono (splitIso (g ≫ f) (d₁ L K)).hom).mp
  simp only [tensorIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [split_comp, ← Functor.map_comp_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Functor.map_comp, Category.assoc, ← δ_natural_assoc,
    ← Category.assoc, split_comp, Category.assoc, Category.assoc,
    tensorHom_comp_tensorHom, hx, hy, tensorHom_comp_tensorHom]

private theorem tensorIso_pull (g : U ⟶ T) (f : T ⟶ S) (k : U ⟶ S) (h : g ≫ f = k)
    (x : (pullback f).obj (𝟙_ S.Modules) ≅ (pullback f).obj L.obj)
    (y : (pullback f).obj (𝟙_ S.Modules) ≅ (pullback f).obj K.obj)
    (x' : (pullback k).obj (𝟙_ S.Modules) ≅ (pullback k).obj L.obj)
    (y' : (pullback k).obj (𝟙_ S.Modules) ≅ (pullback k).obj K.obj)
    (hx : x'.hom = pullHom (F := modulesPseudofunctor) x.hom g k k h h)
    (hy : y'.hom = pullHom (F := modulesPseudofunctor) y.hom g k k h h) :
    (tensorIso L K k x' y').hom =
      pullHom (F := modulesPseudofunctor) (tensorIso L K f x y).hom g k k h h := by
  subst k
  have he (A : S.Modules) :
      (pullbackCongr (rfl : g ≫ f = g ≫ f)).inv.app A = 𝟙 _ ∧
      (pullbackCongr (rfl : g ≫ f = g ≫ f)).hom.app A = 𝟙 _ := ⟨rfl, rfl⟩
  simp only [modulesPseudofunctor_pullHom, (he _).1, (he _).2,
    Category.id_comp, Category.comp_id] at hx hy ⊢
  apply (Iso.eq_inv_comp ((pullbackComp g f).app (𝟙_ S.Modules))).mpr
  apply tensorIso_comp
  · rw [hx, Iso.hom_inv_id_app_assoc]
  · rw [hy, Iso.hom_inv_id_app_assoc]

/-- A frame over a varying test scheme. -/
abbrev Frame (U : (Over S)ᵒᵖ) := (frameSheaf L.obj etale_le_fpqc).obj.obj U

/-- Frame of the tensor product induced by two frames. -/
def pair (U : (Over S)ᵒᵖ) (x : Frame L U) (y : Frame K U) : Frame (L.tensorProduct K) U :=
  (frameSheafObjEquiv _ U.unop).symm (tensorIso L K U.unop.hom
    (frameSheafObjEquiv _ U.unop x) (frameSheafObjEquiv _ U.unop y))

theorem pair_map {U V : (Over S)ᵒᵖ} (f : U ⟶ V) (x : Frame L U) (y : Frame K U) :
    (frameSheaf (L.tensorProduct K).obj etale_le_fpqc).obj.map f (pair L K U x y) =
      pair L K V ((frameSheaf L.obj etale_le_fpqc).obj.map f x)
        ((frameSheaf K.obj etale_le_fpqc).obj.map f y) := by
  apply (frameSheafObjEquiv _ V.unop).injective
  apply Iso.ext
  refine (frameSheafObjEquiv_map_hom _ f.unop (pair L K U x y)).trans ?_
  simp only [pair, Equiv.apply_symm_apply]
  exact (tensorIso_pull L K f.unop.left U.unop.hom V.unop.hom (Over.w f.unop) _ _ _ _
    (frameSheafObjEquiv_map_hom _ f.unop x) (frameSheafObjEquiv_map_hom _ f.unop y)).symm

private theorem unit_tensor_smul (a b : Γ(T, ⊤)) :
    (globalSectionsSmul (𝟙_ T.Modules) a ⊗ₘ globalSectionsSmul (𝟙_ T.Modules) b) =
      globalSectionsSmul (𝟙_ T.Modules ⊗ 𝟙_ T.Modules) (a * b) := by
  apply (cancel_mono (λ_ (𝟙_ T.Modules)).hom).mp
  rw [globalSectionsSmul_naturality, tensorHom_def, Category.assoc,
    leftUnitor_naturality, ← Category.assoc, unitors_equal, rightUnitor_naturality,
    Category.assoc, ← unitors_equal, mul_comm, globalSectionsSmul_mul]

private theorem tensor_smul {A : T.Modules} (e : A ≅ 𝟙_ T.Modules) (a b : Γ(T, ⊤)) :
    (globalSectionsSmul A a ⊗ₘ globalSectionsSmul A b) =
      globalSectionsSmul (A ⊗ A) (a * b) := by
  apply (cancel_mono (e.hom ⊗ₘ e.hom)).mp
  rw [globalSectionsSmul_naturality, tensorHom_comp_tensorHom, globalSectionsSmul_naturality,
    globalSectionsSmul_naturality, ← tensorHom_comp_tensorHom, unit_tensor_smul]

theorem pair_smul (U : (Over S)ᵒᵖ) (a b : (scalars S).obj.obj U)
    (x : Frame L U) (y : Frame K U) :
    pair L K U (a • x) (b • y) = (a * b) • pair L K U x y := by
  apply (frameSheafObjEquiv _ U.unop).injective
  apply Iso.ext
  simp only [pair, Equiv.apply_symm_apply, frameSheafObjEquiv_smul, tensorIso,
    Iso.trans_hom, Iso.symm_hom, asIso_hom, tensorIso_hom, map_mul, mul_inv, Units.val_mul]
  rw [← tensorHom_comp_tensorHom, tensor_smul (pullbackObjUnitIso U.unop.hom),
    globalSectionsSmul_naturality_assoc, Category.assoc]

end Surfaces.Red.Kummer
