/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CoextensionLaws
public import Surfaces.Eff.FiniteRestriction
public import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation

/-! # Coherence of the finite dual over a locally Noetherian scheme -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open Scheme.Modules Opposite
namespace Surfaces.Eff.FiniteDuality
universe u
variable {X Y : Scheme.{u}}

open Surfaces.Eff.Coextension

attribute [local instance low] action tower

/-- The coextended module is finite over the larger ring, with the action
by precomposition. No flatness of the ring map is required. -/
theorem coextend_fp {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [Module.Finite A B] (M : Type u) [AddCommGroup M] [Module A M]
    [Module.Finite A M] :
    Module.FinitePresentation B
      ((ModuleCat.coextendScalars (algebraMap A B)).obj (ModuleCat.of A M)) := by
  have : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  have : Module.Finite A (B →ₗ[A] M) := inferInstance
  have := Module.Finite.of_restrictScalars_finite A B (B →ₗ[A] M)
  have := Module.Finite.equiv (moduleCatEquiv A B M)
  exact Module.finitePresentation_of_finite _ _

variable [IsLocallyNoetherian X] (f : Y ⟶ X) [IsFinite f] (W : X.Modules)
  [W.IsFinitePresentation]

theorem affine_coextend_fp {U : X.Opens} (h : IsAffineOpen U) :
    (tilde ((ModuleCat.coextendScalars (f.app U).hom).obj
      ((sectionsFunctor U).obj W))).IsFinitePresentation := by
  let := (f.app U).hom.toAlgebra
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, h⟩
  have : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := f.finite_app U h
  have : Module.Finite Γ(X, U) Γ(W, U) := W.finite_sections_of_isAffineOpen U h
  have : Module.FinitePresentation Γ(Y, f ⁻¹ᵁ U)
      ((ModuleCat.coextendScalars (f.app U).hom).obj ((sectionsFunctor U).obj W)) :=
    coextend_fp (A := Γ(X, U)) (B := Γ(Y, f ⁻¹ᵁ U)) Γ(W, U)
  exact isFinitePresentation_tilde _

variable [QuasiSeparatedSpace Y] (D : Cover X)

/-- The internal Hom description of the finite dual as a module on the base. -/
def pushforwardIso (F : X.Modules) [F.IsQuasicoherent] :
    (pushforward f).obj (dual f F D) ≅ (ihom (algebraSheaf f)).obj F :=
  have : (algebraSheaf f).IsFinitePresentation :=
    isFinitePresentation_pushforward_of_isFinite f (𝟙_ Y.Modules)
  have := comparison_iso f (counit f F D) (bijective f F D)
  asIso (comparison f (counit f F D))

/-- For finite maps over a locally Noetherian target, the right adjoint
takes finitely presented modules to finitely presented modules. -/
theorem dual_fp : (dual f W D).IsFinitePresentation := by
  have : (algebraSheaf f).IsFinitePresentation :=
    isFinitePresentation_pushforward_of_isFinite f (𝟙_ Y.Modules)
  apply isFinitePresentation_of_isFinitePresentation_restrict _ _
    (f.iSup_preimage_eq_top D.covers)
  intro i
  let h := (D.aff i).preimage f
  apply (isFinitePresentation_restrict_iff_of_isIso _ h.isoSpec.inv).mp
  exact (SheafOfModules.isFinitePresentation (Spec Γ(Y, f ⁻¹ᵁ D.U i)).ringCatSheaf).prop_of_iso
    ((chartEquiv W f D i).symm ≪≫
      (restrictFunctorComp h.isoSpec.inv (f ⁻¹ᵁ D.U i).ι).app (dual f W D))
    (affine_coextend_fp f W (D.aff i))

end Surfaces.Eff.FiniteDuality
