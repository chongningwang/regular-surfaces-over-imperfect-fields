/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BoxExchange

/-! # Evaluation on a rectangle in a pair of schemes -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


variable {X Y Z : Scheme.{u}} (p : Z ⟶ X) (q : Z ⟶ Y)
    {U : X.Opens} {V : Y.Opens} {W : Z.Opens}
    (i : W ≤ p ⁻¹ᵁ U) (j : W ≤ q ⁻¹ᵁ V)
    (P K : InvertibleSheaf X) (Q L : InvertibleSheaf Y)
    (T H R : InvertibleSheaf Z)
    (a : (pullback p).obj P.obj ⊗ (pullback q).obj Q.obj ≅ T.obj)
    (b : (pullback p).obj (homLine P K).obj ⊗ (pullback q).obj (homLine Q L).obj ≅ H.obj)
    (c : (pullback p).obj K.obj ⊗ (pullback q).obj L.obj ≅ R.obj)

theorem exterior_local :
    ∃ e : H.obj ≅ (homLine T R).obj,
      ∀ (s : Γ((homLine P K).obj, ⊤)) (t : Γ((homLine Q L).obj, ⊤))
        (x : Γ(P.obj, U)) (y : Γ(Q.obj, V)),
      (sectionMap T R (e.hom.app ⊤ (b.hom.app ⊤
        (tmulRight ((pullback p).obj (homLine P K).obj)
          (q.pullbackSections (homLine Q L).obj ⊤ t)
          (p.pullbackSections (homLine P K).obj ⊤ s))))).app W
        (a.hom.app W (tmulRight ((pullback p).obj P.obj)
          (q.pullbackSectionsLE Q.obj V W j y) (p.pullbackSectionsLE P.obj U W i x))) =
      c.hom.app W (tmulRight ((pullback p).obj K.obj)
        (q.pullbackSectionsLE L.obj V W j ((sectionMap Q L t).app V y))
        (p.pullbackSectionsLE K.obj U W i ((sectionMap P K s).app U x))) := by
  let F := pullEval p P K
  let G := pullEval q Q L
  obtain ⟨e, he⟩ := identify T R H.obj (exchange a b c F G)
  refine ⟨e, fun s t x y ↦ ?_⟩
  erw [he, ← app_res b.hom W.leTop]
  have h :
      ((pullback p).obj (homLine P K).obj ⊗ (pullback q).obj (homLine Q L).obj).presheaf.map
        W.leTop.op (tmulRight ((pullback p).obj (homLine P K).obj)
          (q.pullbackSections (homLine Q L).obj ⊤ t)
          (p.pullbackSections (homLine P K).obj ⊤ s)) =
      tmulRight ((pullback p).obj (homLine P K).obj)
        (q.pullbackSectionsLE (homLine Q L).obj ⊤ W le_top t)
        (p.pullbackSectionsLE (homLine P K).obj ⊤ W le_top s) := by
    erw [q.pullbackSectionsLE_apply (homLine Q L).obj ⊤ W le_top t,
      p.pullbackSectionsLE_apply (homLine P K).obj ⊤ W le_top s]
    exact map_tmulRight ((pullback p).obj (homLine P K).obj) W.leTop
      (L := (pullback q).obj (homLine Q L).obj) _ _
  erw [h, exchange_app a b c F G, pullEval_local p P K i, pullEval_local q Q L j]

end Surfaces.Eff.ProductTrace
