/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteTransport
public import Surfaces.Eff.PerfectForm
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward

/-! # The finite dual on spectra and its Frobenius trivialization -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Eff.FiniteDuality

universe u

/-- The global right adjoint on affine schemes is the associated sheaf of
coextension. This comparison is natural in the coefficient module. -/
def specComparison {R S : CommRingCat.{u}} (g : R ⟶ S) (D : Cover (Spec R)) :
    tildeEquiv.functor ⋙ upperFlat (Spec.map g) D ≅
      ModuleCat.coextendScalars g.hom ⋙ tildeEquiv.functor := by
  let e : directImage (Spec.map g) ⋙ tildeEquiv.inverse ≅
      tildeEquiv.inverse ⋙ ModuleCat.restrictScalars g.hom :=
    Functor.isoWhiskerLeft (SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf).ι
      (pushforwardCompModuleSpecΓFunctorIso g)
  exact Adjunction.rightAdjointUniq
    (((adjunction (Spec.map g) D).comp tildeEquiv.symm.toAdjunction).ofNatIsoLeft e)
    (tildeEquiv.symm.toAdjunction.comp
      (ModuleCat.restrictCoextendScalarsAdj g.hom))

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

/-- A Frobenius functional trivializes the relative dualizing sheaf of Spec A. -/
def specGenerator (D : Cover (Spec (.of k))) [Module.Finite k A]
    {φ : A →ₗ[k] k} (hf : φ.IsFrobeniusFunctional) :
    (𝟙_ (Spec (.of A)).Modules) ≅
      dual (Spec.map (CommRingCat.ofHom (algebraMap k A))) (𝟙_ (Spec (.of k)).Modules) D := by
  have h : FixedDual.Perfect φ := LinearMap.isFrobeniusFunctional_iff_bijective.mp hf
  let i := (h.generator.trans (Coextension.moduleCatEquiv k A k)).toModuleIso
  let e := (specComparison (CommRingCat.ofHom (algebraMap k A)) D).app (ModuleCat.of k k)
  exact tildeSelf.symm ≪≫ (tilde.functor (.of A)).mapIso i ≪≫
    (SheafOfModules.isQuasicoherent (Spec (.of A)).ringCatSheaf).ι.mapIso e.symm

end Surfaces.Eff.FiniteDuality
