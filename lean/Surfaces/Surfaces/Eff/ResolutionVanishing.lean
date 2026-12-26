/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ResolutionExcision
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Quasicoherent
public import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct

/-! # First cohomology after tensoring with a pullback -/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules Functor.LaxMonoidal

namespace Surfaces.Eff.ResolutionApproximation

universe u

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsNoetherian X] (f : X ⟶ Y) (P : X.Modules) (N : Y.Modules)
  [P.IsFinitePresentation] [N.IsFinitePresentation]

include k

/-- Pull back a finite free cover on the affine base. The kernel contributes
nothing in degree two, so vanishing for the finite sum descends to the quotient. -/
theorem affine [IsAffine Y] (van : Subsingleton (Cohomology P 1))
    (cd : ∀ K : X.Modules, K.IsFinitePresentation → Subsingleton (Cohomology K 2)) :
    Subsingleton (Cohomology (P ⊗ (Scheme.Modules.pullback f).obj N) 1) := by
  classical
  obtain ⟨D, hD⟩ := N.exists_isFinite_presentation_of_isAffine
  let I := D.generators.I
  have : Finite I := hD.isFiniteType_generators.finite
  let _ : Fintype I := Fintype.ofFinite _
  let F : Y.Modules := SheafOfModules.free I
  let q : F ⟶ N := D.generators.π
  have : Epi q := D.generators.epi
  let H := Scheme.Modules.pullback f
  let r := P ◁ H.map q
  have : Epi r := (tensorLeft P).map_epi (H.map q)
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
  have vs : Subsingleton (Cohomology (⨁ fun _ : I ↦ P) 1) :=
    (cohomologyBiproductLinearEquiv k (fun _ : I ↦ P) 1).toEquiv.subsingleton
  have : Subsingleton (Cohomology (P ⊗ H.obj F) 1) :=
    @Equiv.subsingleton _ _ ((cohomologyFunctor X 1).mapIso e).addCommGroupIsoToAddEquiv.toEquiv vs
  have : (P ⊗ H.obj F).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := X.sheaf)
  have : (P ⊗ H.obj N).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := X.sheaf)
  have a : (ShortComplex.kernelSequence r).ShortExact :=
    .mk' (ShortComplex.kernelSequence_exact _) inferInstance inferInstance
  have sur : Function.Surjective (cohomologyMap r 1) :=
    cohomologyMap_surjective a 1 2 rfl (cd _ (isFinitePresentation_kernel r))
  exact sur.subsingleton

/-- Apply the affine calculation to the restriction over a chart downstairs. -/
theorem on_preimage (U : Y.Opens) (hu : IsAffineOpen U)
    (van : Subsingleton (Cohomology (P.restrict (f ⁻¹ᵁ U).ι) 1))
    (cd : ∀ K : (f ⁻¹ᵁ U).toScheme.Modules, K.IsFinitePresentation →
      Subsingleton (Cohomology K 2)) :
    Subsingleton (cohomologyOn (P ⊗ (Scheme.Modules.pullback f).obj N) 1 (f ⁻¹ᵁ U)) := by
  let W := f ⁻¹ᵁ U
  let g := f.resLE U W (le_refl W)
  let F := restrictFunctor W.ι
  let B := P ⊗ (Scheme.Modules.pullback f).obj N
  have : IsAffine U.toScheme := hu
  let _ : W.toScheme.Over (Spec (.of k)) := ⟨W.ι ≫ X ↘ Spec (.of k)⟩
  let e : F.obj B ≅ P.restrict W.ι ⊗ (Scheme.Modules.pullback g).obj (N.restrict U.ι) :=
    (asIso (μ F P ((Scheme.Modules.pullback f).obj N))).symm ≪≫
      whiskerLeftIso (F.obj P) ((restrictPullbackIso f U W le_rfl).app N)
  have : IsNoetherian W.toScheme := isNoetherian_of_finiteType W.ι
  have v := affine k g (P.restrict W.ι) (N.restrict U.ι) van cd
  have d := cohomologyOnOpensRangeIso W.ι B 1
  rw [Scheme.Opens.opensRange_ι] at d
  let t := (d ≪≫ (cohomologyFunctor W.toScheme 1).mapIso e).addCommGroupIsoToAddEquiv
  exact @Equiv.subsingleton _ _ t.toEquiv v

end Surfaces.Eff.ResolutionApproximation
