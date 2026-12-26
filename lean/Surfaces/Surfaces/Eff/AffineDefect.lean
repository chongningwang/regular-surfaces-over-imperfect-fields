/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base

/-! # Comparing the global defect with first cohomology above an affine open -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules

namespace Surfaces.Eff

universe u

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [Y.Over (Spec (.of k))]

theorem affine_defect [X.Over (Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    [QuasiCompact f] [QuasiSeparated f] [IsAffine Y] (M : X.Modules) [M.IsQuasicoherent] :
    Nonempty (Γ((f.higherDirectImage 1).obj M, ⊤) ≃ₗ[k] Cohomology M 1) := by
  let a := f.higherDirectImagePresheafSectionsLinearEquiv M 1 (isAffineOpen_top Y)
  let b := ((f.higherDirectImagePresheafToPresheafIso M 1).app (.op ⊤)).addCommGroupIsoToAddEquiv
  let c := cohomologyOnTopLinearEquiv M 1
  refine ⟨{ a.symm.toAddEquiv.trans (b.trans c.toAddEquiv) with map_smul' := ?_ }⟩
  intro r x
  change c (b (a.symm (r • x))) = r • c (b (a.symm x))
  have eq : f.appTop (baseRingToGlobalSections k Y r) = baseRingToGlobalSections k X r := by
    rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply,
      ← HomIsOver.comp_over (f := f) (S := Spec (.of k)),
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  erw [base_smul_globalSections, _root_.map_smul, base_smul_cohomology, ← eq, ← c.map_smul]
  apply congrArg c
  have h := f.higherDirectImagePresheafToPresheafIso_hom_app_smul M 1
    (baseRingToGlobalSections k Y r) ⊤ (a.symm x)
  rw [show (⊤ : Y.Opens).leTop.op = 𝟙 _ from rfl, Y.presheaf.map_id] at h
  exact h

end Surfaces.Eff
