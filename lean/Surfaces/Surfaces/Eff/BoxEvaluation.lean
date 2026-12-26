/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BoxTensor
public import Surfaces.Eff.ExteriorPairing

/-! # Realizing a perfect evaluation by an identification of Hom lines -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


variable {X : Scheme.{u}} (P K : InvertibleSheaf X) (T : X.Modules)

/-- Tensor cancellation supplies an identification with the Hom line whose evaluation
is the given one, including its action on local sections. -/
theorem identify (a : P.obj ⊗ T ≅ K.obj) :
    ∃ e : T ≅ (homLine P K).obj, ∀ (s : Γ(T, ⊤)) (W : X.Opens) (u : Γ(P.obj, W)),
      (sectionMap P K (e.hom.app ⊤ s)).app W u =
        a.hom.app W (tmulRight P.obj (T.presheaf.map W.leTop.op s) u) := by
  have : (tensorRight P.obj).IsEquivalence := by
    rw [← P.tensorRightDualEquivalence_inverse]
    infer_instance
  have : (tensorLeft P.obj).IsEquivalence :=
    Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight P.obj).symm
  let H := Functor.FullyFaithful.ofFullyFaithful (tensorLeft P.obj)
  let e : T ≅ (homLine P K).obj := H.preimageIso (a ≪≫ (evaluate P K).symm)
  have eq : P.obj ◁ e.hom ≫ (evaluate P K).hom = a.hom := by
    have h : P.obj ◁ e.hom = a.hom ≫ (evaluate P K).inv :=
      H.map_preimage (a.hom ≫ (evaluate P K).inv)
    rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨e, fun s W u ↦ ?_⟩
  rw [sectionMap_app, ← app_res, ← whiskerLeft_app_tmulRight,
    ← ConcreteCategory.comp_apply, ← Hom.comp_app, eq]

end Surfaces.Eff.ProductTrace
