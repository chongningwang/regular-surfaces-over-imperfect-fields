/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.WeightStalk

/-! # Sections of the absolute determinant on the quotient -/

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

theorem presentation : yTop.IsFinitePresentation := by
  let D (i : YIdx) := (yOpen i).openMap.opensRange
  refine isFinitePresentation_of_isFinitePresentation_restrict yTop D ?_ ?_
  · apply top_unique
    intro y _
    obtain ⟨a, q, hd, rfl⟩ := y_open_cover y
    exact (le_iSup D a) ((yOpen a).mem_openMap q hd)
  intro i
  let f := (yOpen i).openMap
  apply (isFinitePresentation_restrict_iff_of_isIso _ f.isoOpensRange.hom).mp
  have e : yTop.restrict f ≅ (yTop.restrict (D i).ι).restrict f.isoOpensRange.hom :=
    eqToIso (show yTop.restrict f = yTop.restrict (f.isoOpensRange.hom ≫ f.opensRange.ι)
      by simp) ≪≫
      (restrictFunctorComp f.isoOpensRange.hom (D i).ι).app yTop
  exact (SheafOfModules.isFinitePresentation _).prop_of_iso ((yOpen i).topFrame ≪≫ e)
    (inferInstanceAs (𝟙_ (Spec (.of (yOpen i).kernel)).Modules).IsFinitePresentation)

theorem val_inj (y : Y) : Function.Injective (val y) := by
  obtain ⟨a, q, hd, rfl⟩ := y_open_cover y
  intro m n h
  apply yTopLine.ev_injective (yTop_isGenerator a q hd)
  exact yFunctionFieldEquiv.injective (Subtype.ext ((div_left_inj₀ scale_ne).mp h))

variable (V : Y.Opens)

def atPoint (y : Y) (hy : y ∈ V) : Γ(yTop, V) →+ L where
  toFun t := val y (germOf yTop.val V y hy t)
  map_zero' := by simp [val, germOf]
  map_add' := by intros; simp [val, germOf, add_div]

theorem same (y z : Y) (hy : y ∈ V) (hz : z ∈ V) (t : Γ(yTop, V)) :
    atPoint V y hy t = atPoint V z hz t := by
  change val _ _ = val _ _
  rw [val, val, yTopLine.ev_germ V y z hy hz t]

theorem lift_value (z : L) (h : ∀ y ∈ V, ∃ m : stalk y, val _ m = z) :
    ∃ t : Γ(yTop, V), ∀ y (hy : y ∈ V), atPoint V y hy t = z := by
  let G : TopCat.Sheaf Ab Y := (SheafOfModules.toSheaf Y.ringCatSheaf).obj yTop
  have aux (y : V) : ∃ W : Y.Opens, ∃ (_ : W ≤ V) (hy : y.val ∈ W) (s : Γ(yTop, W)),
      atPoint W y.val hy s = z := by
    obtain ⟨m, hm⟩ := h y y.property
    obtain ⟨W, i, hw, t, ht⟩ := (modulePresheafAbPresheaf Y yTop.val).exists_le_germ_eq m y.property
    exact ⟨W, i, hw, t, (congrArg (val y) ht).trans hm⟩
  choose W i hw s hs using aux
  have value (y : V) (x : Y) (hx : x ∈ W y) : atPoint _ x hx (s y) = z :=
    (same _ x y hx (hw y) _).trans (hs y)
  obtain ⟨t, ht, -⟩ := G.existsUnique_gluing' W V (fun y ↦ homOfLE (i y))
    (fun x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hw _⟩) s (by
      intro a b
      apply TopCat.Presheaf.section_ext G
      intro p hp
      apply val_inj p
      have ea := RationalLine.germ_res' yTop.val (TopologicalSpace.Opens.infLELeft (W a) (W b))
        p hp (s a)
      have eb := RationalLine.germ_res' yTop.val (TopologicalSpace.Opens.infLERight (W a) (W b))
        p hp (s b)
      exact (congrArg (val p) ea).trans (((value a p hp.1).trans (value b p hp.2).symm).trans
        (congrArg (val p) eb).symm))
  refine ⟨t, fun y hy ↦ ?_⟩
  let p : V := ⟨y, hy⟩
  have eq := (modulePresheafAbPresheaf Y yTop.val).germ_res_apply (homOfLE (i p)) y (hw p) t
  exact (congrArg (val y) (eq.symm.trans (congrArg
    ((modulePresheafAbPresheaf Y yTop.val).germ (W p) y (hw p)) (ht p)))).trans (hs p)

end
end Surfaces.Eff.OrderFive.Weight
