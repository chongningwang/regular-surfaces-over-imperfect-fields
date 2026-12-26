/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Sections of a tensor product with a free sheaf pulled back from the point -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules
open scoped TensorProduct

namespace Surfaces.Eff.ProductTrace

universe u

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]

def sectionsPush (f : Y ⟶ X) (w : f ≫ X ↘ Spec (.of k) = Y ↘ Spec (.of k)) (M : Y.Modules) :
    Γ(M, ⊤) ≃ₗ[k] Γ((pushforward f).obj M, ⊤) :=
  { AddEquiv.refl _ with
    map_smul' := fun r x ↦ by
      refine Eq.trans ?_ (base_smul_globalSections k X ((pushforward f).obj M) r x).symm
      rw [base_smul_globalSections,
        baseRingToGlobalSections_apply, baseRingToGlobalSections_apply, ← w,
        Scheme.Hom.comp_appTop]
      rfl }

def sectionsIso {M N : X.Modules} (e : M ≅ N) : Γ(M, ⊤) ≃ₗ[k] Γ(N, ⊤) :=
  (cohomologyZeroBaseLinearEquiv k X M).symm.trans
    ((cohomologyBaseLinearEquivOfIso k e 0).trans (cohomologyZeroBaseLinearEquiv k X N))

/-- Use the same basis to trivialize the direct image and coordinatize its sections. -/
def coordinates [IsProper (Y ↘ Spec (.of k))] (M : Y.Modules) [M.IsQuasicoherent]
    [Module.Finite k (Cohomology M 0)] :
    Σ (I : Type u), Fintype I × (Γ(M, ⊤) ≃ₗ[k] (I → k)) ×
      ((pushforward (Y ↘ Spec (.of k))).obj M ≅ SheafOfModules.free I) := by
  let N := (pushforward (Y ↘ Spec (.of k))).obj M
  let V := (moduleSpecΓFunctor (R := .of k)).obj N
  let e : Γ(M, ⊤) ≃ₗ[k] V :=
    { AddEquiv.refl _ with
      map_smul' := fun r x ↦ by
        rw [base_smul_globalSections, baseRingToGlobalSections_apply]
        rfl }
  have : Module.Finite k V :=
    Module.Finite.equiv ((cohomologyZeroBaseLinearEquiv k Y M).trans e)
  let b := Module.Free.chooseBasis k V
  let I := Module.Free.ChooseBasisIndex k V
  refine ⟨I, Fintype.ofFinite _, e.trans b.equivFun, (asIso N.fromTildeΓ).symm ≪≫ ?_⟩
  exact (tilde.functor (.of k)).mapIso b.repr.toModuleIso ≪≫ tildeFinsupp I

/-- Tensoring a pullback of a free sheaf with P takes one copy of P per coordinate. -/
def sectionsFree (P : X.Modules) (I : Type u) [Fintype I] :
    Γ(P, ⊤) ⊗[k] (I → k) ≃ₗ[k]
      Γ(P ⊗ (Scheme.Modules.pullback (X ↘ Spec (.of k))).obj (SheafOfModules.free I), ⊤) := by
  classical
  let f := X ↘ Spec (.of k)
  let H := Scheme.Modules.pullback f
  let Y := Spec (.of k)
  let F : Y.Modules := SheafOfModules.free I
  have : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  have : HasBiproduct (C := Y.Modules) fun _ : I ↦ 𝟙_ Y.Modules := HasBiproduct.of_hasCoproduct _
  have : HasBiproduct (C := X.Modules) fun _ : I ↦ 𝟙_ X.Modules := HasBiproduct.of_hasCoproduct _
  have : HasBiproduct (C := X.Modules) fun _ : I ↦ P := HasBiproduct.of_hasCoproduct _
  have : PreservesBiproduct (fun _ : I ↦ 𝟙_ Y.Modules) H :=
    preservesBiproduct_of_preservesCoproduct H
  have : HasBiproduct (H.obj ∘ fun _ : I ↦ 𝟙_ Y.Modules) := HasBiproduct.of_hasCoproduct _
  let d : H.obj F ≅ (⨁ fun _ : I ↦ 𝟙_ X.Modules) :=
    H.mapIso (TauCeti.SheafOfModules.biproductIsoFree (R := Y.sheaf) I).symm ≪≫
      H.mapBiproduct (fun _ : I ↦ 𝟙_ Y.Modules) ≪≫ biproduct.mapIso fun _ ↦ pullbackObjUnitIso f
  let e : P ⊗ H.obj F ≅ (⨁ fun _ : I ↦ P) :=
    whiskerLeftIso P d ≪≫ (tensorLeft P).mapBiproduct _ ≪≫ biproduct.mapIso fun _ ↦ ρ_ P
  exact (TensorProduct.piScalarRight k k Γ(P, ⊤) I).trans
    (((cohomologyZeroBaseLinearEquiv k X _).symm.trans
      ((cohomologyBaseLinearEquivOfIso k e 0).trans
      ((cohomologyBiproductLinearEquiv k (fun _ : I ↦ P) 0).trans
        (LinearEquiv.piCongrRight fun _ ↦ cohomologyZeroBaseLinearEquiv k X P)))).symm)

end Surfaces.Eff.ProductTrace
