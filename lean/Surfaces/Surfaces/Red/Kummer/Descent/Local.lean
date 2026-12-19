/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Descent.Effectivity
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Affine
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Zariski

/-! # Rank-one descent on affine schemes and on Zariski covers -/

public section
noncomputable section

open CategoryTheory Opposite MonoidalCategory PresheafOfGroups
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Pseudofunctor.LocallyDiscreteOpToCat

namespace Surfaces.Red.Kummer

universe u

open TauCeti.AlgebraicGeometry.SheafOfModules

/-- A single faithfully flat map of affine schemes realizes any units cocycle. -/
theorem realized_spec {R B : CommRingCat.{u}} (φ : R ⟶ B)
    [Flat (Spec.map φ)] [Surjective (Spec.map φ)]
    (c : OneCocycle (scalars (Spec R)).obj (fun _ : PUnit.{u + 1} ↦ Over.mk (Spec.map φ))) :
    Realized (fun _ : PUnit.{u + 1} ↦ Spec.map φ) c := by
  have := isEquivalence_toDescentData_specMap.{u, u} φ
  apply realized_of_descent
  intro N h
  have := N.property
  exact isInvertible_of_pullback_specMap φ
    ((flat_and_surjective_SpecMap_iff φ).mp ⟨inferInstance, inferInstance⟩)
    N.obj ((isInvertible _).prop_of_iso (h PUnit.unit).some inferInstance)

variable {S : Scheme.{u}}

/-- On a Zariski cover the descended quasi-coherent sheaf is locally trivial. -/
theorem realized_openCover (𝒰 : S.OpenCover.{u})
    (c : OneCocycle (scalars S).obj (fun i ↦ Over.mk (𝒰.f i))) :
    Realized 𝒰.f c := by
  have := qcohPseudofunctor.isEquivalence_toDescentData (J := zariskiTopology)
    𝒰.f 𝒰.mem_grothendieckTopology
  apply realized_of_descent
  intro N h
  apply (isInvertible_iff_forall_restrict 𝒰 N.obj).mpr
  intro i
  exact (isInvertible _).prop_of_iso
    ((h i).some ≪≫ ((restrictFunctorIsoPullback (𝒰.f i)).app N.obj).symm) inferInstance

end Surfaces.Red.Kummer
