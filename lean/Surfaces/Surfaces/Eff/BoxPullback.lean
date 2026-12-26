/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BoxEvaluation
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-! # Evaluation of Hom lines after pullback -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


variable {X Y : Scheme.{u}} (p : Y ⟶ X) (P K : InvertibleSheaf X)

def pullEval :
    (pullback p).obj P.obj ⊗ (pullback p).obj (homLine P K).obj ≅ (pullback p).obj K.obj :=
  ((pullbackTensorLeftIso p P.obj).app (homLine P K).obj).symm ≪≫
    (pullback p).mapIso (evaluate P K)

theorem pullEval_app {U : X.Opens} (s : Γ((homLine P K).obj, ⊤)) (x : Γ(P.obj, U)) :
    (pullEval p P K).hom.app (p ⁻¹ᵁ U) (tmulRight ((pullback p).obj P.obj)
      (p.pullbackSections (homLine P K).obj U ((homLine P K).obj.presheaf.map U.leTop.op s))
      (p.pullbackSections P.obj U x)) =
    p.pullbackSections K.obj U ((sectionMap P K s).app U x) := by
  let N := (homLine P K).obj
  let y := N.presheaf.map U.leTop.op s
  let e : (pullback p).obj (P.obj ⊗ N) ≅ (pullback p).obj P.obj ⊗ (pullback p).obj N :=
    (pullbackTensorLeftIso p P.obj).app N
  have he : e.hom.app (p ⁻¹ᵁ U) (p.pullbackSections (P.obj ⊗ N) U (tmulRight P.obj y x)) =
      tmulRight ((pullback p).obj P.obj) (p.pullbackSections N U y)
        (p.pullbackSections P.obj U x) := by
    rw [tmulRight_apply, tmulRight_apply]
    unfold e
    rw [Iso.app_hom, pullbackTensorLeftIso_hom_app]
    exact p.δ_app_pullbackSections_μ P.obj U N x y
  rw [sectionMap_app]
  have hv := p.pullbackSections_naturality (P.obj ⊗ N) U (evaluate P K).hom (tmulRight P.obj y x)
  refine Eq.trans ?_ hv
  unfold pullEval
  rw [Iso.trans_hom, Hom.comp_app, ConcreteCategory.comp_apply]
  apply congrArg
  exact (congrArg (e.inv.app (p ⁻¹ᵁ U)) he.symm).trans (app_inv e _)

theorem pullEval_local {U : X.Opens} {W : Y.Opens} (i : W ≤ p ⁻¹ᵁ U)
    (s : Γ((homLine P K).obj, ⊤)) (x : Γ(P.obj, U)) :
    (pullEval p P K).hom.app W (tmulRight ((pullback p).obj P.obj)
      (p.pullbackSectionsLE (homLine P K).obj ⊤ W le_top s)
      (p.pullbackSectionsLE P.obj U W i x)) =
    p.pullbackSectionsLE K.obj U W i ((sectionMap P K s).app U x) := by
  rw [← p.pullbackSectionsLE_map (homLine P K).obj ⊤ W le_top U.leTop i s,
    Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
    Scheme.Hom.pullbackSectionsLE_apply, ← map_tmulRight, app_res, pullEval_app]

end Surfaces.Eff.ProductTrace
