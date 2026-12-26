/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.DoubleCover

/-! # Pullback of a double boundary represented by a function -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory

namespace Surfaces.Eff

universe u

namespace DoubleCover

variable {X Y T : Scheme.{u}} (C : DoubleCover Y) (q : Y ⟶ X)

def ofFunction (s : Γ(Y, C.overlap)) :
    Cohomology ((pullback q).obj (𝟙_ X.Modules)) 2 :=
  C.boundary _ ((pullbackObjUnitIso q).inv.app C.overlap s)

theorem ofFunction_mul (r : Γ(Y, ⊤)) (s : Γ(Y, C.overlap)) :
    C.ofFunction q (Y.presheaf.map C.overlap.leTop.op r * s) = r • C.ofFunction q s := by
  rw [ofFunction, ofFunction, ← boundary_smul]
  exact congrArg (C.boundary _) (Hom.app_smul (pullbackObjUnitIso q).inv
    (Y.presheaf.map C.overlap.leTop.op r) (show Γ(𝟙_ Y.Modules, C.overlap) from s))

private theorem unit_section (a : T ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) :
    ((pullbackComp a q).hom.app (𝟙_ X.Modules)).app (a ⁻¹ᵁ U)
      (a.pullbackSections _ U ((pullbackObjUnitIso q).inv.app U s)) =
    (pullbackObjUnitIso (a ≫ q)).inv.app (a ⁻¹ᵁ U) (a.app U s) := by
  have e : (pullbackObjUnitIso a).inv.app (a ⁻¹ᵁ U) (a.app U s) =
      a.pullbackSections (𝟙_ Y.Modules) U s := by
    erw [← FiniteDuality.unit_pull a U s]
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.hom_inv_id, Hom.id_app]
    rfl
  rw [← pullbackObjUnitIso_inv_comp, Hom.comp_app, Hom.comp_app]
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, e,
    a.pullbackSections_naturality _ U (pullbackObjUnitIso q).inv s]

theorem ofFunction_test (a : T ⟶ Y) {w : T ⟶ X} (e : a ≫ q = w)
    (s : Γ(Y, C.overlap)) (D : DoubleCover T) (h : C.base a = D) :
    LineFrame.testClass a e (C.ofFunction q s) =
      D.ofFunction w (a.appLE C.overlap D.overlap (by subst D; exact le_rfl) s) := by
  subst D w
  rw [ofFunction, boundary_test, ofFunction]
  simp only [eqToHom_refl, Category.comp_id]
  erw [unit_section q a C.overlap s, ← Scheme.Hom.app_eq_appLE]
  rfl

end DoubleCover

end Surfaces.Eff
