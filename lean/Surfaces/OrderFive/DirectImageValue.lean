/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.FormClass
import TauCeti.AlgebraicGeometry.LineBundle.Stalk

/-! # Values of morphisms into the direct image of the structure sheaf -/

open Red61 Red61.Fields Red61.Charts Red61.Contraction Red61.AffineGluing
open Red61.LocalCoordinates Eff SurfaceLib.LineBundle
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.OrderFive.Weight

noncomputable section
set_option backward.isDefEq.respectTransparency false


private local instance : CommRing S.functionField :=
  (inferInstance : Field S.functionField).toCommRing
private local instance : CommRing Y.functionField :=
  (inferInstance : Field Y.functionField).toCommRing
private local instance : Algebra ell S.functionField := functionFieldAlgebra ell sToBase
private local instance : Algebra ell Y.functionField := functionFieldAlgebra ell yToBase

abbrev A := (pushforward rho).obj (𝟙_ S.Modules)
abbrev fiber (N : Y.Modules) (y : Y) := (modulePresheafAbPresheaf Y N.val).stalk y

local instance fiberModule (N : Y.Modules) (y : Y) :
    Module (Y.presheaf.stalk y) (fiber N y) := schemeModuleStalkModule Y N.val y

def back (x : S) (m : fiber A (rho x)) : S.presheaf.stalk x :=
  structureSheafModuleStalkEquiv S x
    (TopCat.Presheaf.stalkPushforward Ab rho.base (structureSheafModule S).presheaf x m)

theorem back_germ (x : S) (V : Y.Opens) (h : rho x ∈ V) (s : Γ(A, V)) :
    back x (germOf A.val V (rho x) h s) =
      S.presheaf.germ (rho ⁻¹ᵁ V) x h s := by
  have e := ConcreteCategory.congr_hom (TopCat.Presheaf.stalkPushforward_germ Ab
    rho.base (structureSheafModule S).presheaf V x h) s
  exact (congrArg (structureSheafModuleStalkEquiv S x) e).trans (unitStalk_germ _ _ _ _)

theorem back_mul (x : S) (a : Y.presheaf.stalk (rho x)) (m : fiber A (rho x)) :
    back x (a • m) = rho.stalkMap x a * back x m := by
  obtain ⟨V, hv, r, rfl⟩ := Y.presheaf.exists_germ_eq a
  obtain ⟨W, i, hw, s, rfl⟩ := (modulePresheafAbPresheaf Y A.val).exists_le_germ_eq m hv
  rw [← Y.presheaf.germ_res_apply (homOfLE i) _ hw]
  change back x (_ • germOf A.val W _ hw s) = _ * back x (germOf A.val W _ hw s)
  rw [← RationalLine.germ_smul', back_germ, back_germ, Scheme.Hom.germ_stalkMap_apply]
  exact map_mul (S.presheaf.germ (rho ⁻¹ᵁ W) x hw).hom
    (rho.app W (Y.presheaf.map (homOfLE i).op r)) s

variable {N P : Y.Modules}

abbrev atStalk (p : N ⟶ P) (y : Y) := modulePresheafStalkMapAddHom Y N.val P.val p.val y

def output (p : N ⟶ A) (x : S) (m : fiber N (rho x)) : L :=
  sf x (back x (atStalk p (rho x) m))

theorem output_mul (p : N ⟶ A) (x : S) (a : Y.presheaf.stalk (rho x)) (m : fiber N (rho x)) :
    output p x (a • m) = yf (rho x) a * output p x m := by
  unfold output atStalk
  rw [modulePresheafStalkMapAddHom_smul, back_mul, map_mul, pull]

theorem output_comp (p : N ⟶ P) (b : P ⟶ A) (x : S) (m : fiber N (rho x)) :
    output (p ≫ b) x m = output b x (atStalk p (rho x) m) := by
  obtain ⟨V, hv, s, rfl⟩ := (modulePresheafAbPresheaf Y N.val).exists_germ_eq m
  unfold output atStalk
  rw [modulePresheafStalkMapAddHom_germ, modulePresheafStalkMapAddHom_germ,
    modulePresheafStalkMapAddHom_germ]
  rfl

theorem output_germ (p : N ⟶ A) (x : S) (V : Y.Opens) [Nonempty (rho ⁻¹ᵁ V)]
    (h : rho x ∈ V) (s : Γ(N, V)) :
    output p x (germOf N.val V _ h s) = rat _ (p.app V s) := by
  unfold output atStalk germOf
  rw [modulePresheafStalkMapAddHom_germ]
  exact (congrArg (sf x) (back_germ x V h (p.app V s))).trans (rat_germ h _)

end
end Surfaces.Eff.OrderFive.Weight
