/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteTrace
public import Surfaces.Eff.FiniteBaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback

/-! # Automorphism transport of the finite counit and trace -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open Scheme.Modules Opposite
namespace Surfaces.Eff.FiniteDuality
universe u
variable {X Y : Scheme.{u}}

variable {f : Y ⟶ X} [IsFinite f] [QuasiSeparatedSpace Y] (D : Cover X)
  {W Z : X.Modules} {R : Y.Modules}

/-- Transport an isomorphism of coefficient sheaves through the right adjoint. -/
def mapIso (f : Y ⟶ X) [IsFinite f] [W.IsQuasicoherent] [Z.IsQuasicoherent]
    (b : W ≅ Z) : dual f W D ≅ dual f Z D :=
  (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapIso
    ((upperFlat f D).mapIso (ObjectProperty.isoMk _
      (X := (⟨W, inferInstanceAs W.IsQuasicoherent⟩ : QuasicoherentSheaf X))
      (Y := (⟨Z, inferInstanceAs Z.IsQuasicoherent⟩ : QuasicoherentSheaf X)) b))

theorem mapIso_counit [W.IsQuasicoherent] [Z.IsQuasicoherent] (b : W ≅ Z) :
    (pushforward f).map (mapIso D f b).hom ≫ counit f Z D = counit f W D ≫ b.hom := by
  let A : QuasicoherentSheaf X := ⟨W, inferInstanceAs W.IsQuasicoherent⟩
  let B : QuasicoherentSheaf X := ⟨Z, inferInstanceAs Z.IsQuasicoherent⟩
  have h := congrArg (·.hom) ((adjunction f D).counit.naturality
    (ObjectProperty.homMk (X := A) (Y := B) b.hom))
  change (pushforward f).map (mapIso D f b).hom ≫ ((adjunction f D).counit.app B).hom =
    ((adjunction f D).counit.app A).hom ≫ b.hom at h
  rw [adjunction_counit, adjunction_counit] at h
  exact h

variable {p : Y ⟶ Y} {g : X ⟶ X} [IsIso p] [IsIso g]
  (w : CommSq p f f g) [IsLocallyNoetherian X] [W.IsQuasicoherent]

/-- Both the source and the base may move. -/
def transport (b : (pullback g).obj W ≅ W) :
    (pullback p).obj (dual f W D) ≅ dual f W D :=
  have : (algebraSheaf f).IsFinitePresentation :=
    isFinitePresentation_pushforward_of_isFinite f (𝟙_ Y.Modules)
  baseChangeIso (IsPullback.of_horiz_isIso w) D D W (.inl inferInstance) ≪≫ mapIso D f b

theorem transport_counit (b : (pullback g).obj W ≅ W) :
    (pushforwardBaseChange w).app (dual f W D) ≫
        (pushforward f).map (transport D w b).hom ≫ counit f W D =
      (pullback g).map (counit f W D) ≫ b.hom := by
  have : (algebraSheaf f).IsFinitePresentation :=
    isFinitePresentation_pushforward_of_isFinite f (𝟙_ Y.Modules)
  rw [transport, Iso.trans_hom, Functor.map_comp, Category.assoc, mapIso_counit,
    ← Category.assoc, ← Category.assoc]
  simpa only [Category.assoc] using congrArg (· ≫ b.hom)
    (baseChange_counit (IsPullback.of_horiz_isIso w) D D W (.inl inferInstance))

theorem transport_unique (b : (pullback g).obj W ≅ W)
    (a : (pullback p).obj (dual f W D) ≅ dual f W D)
    (h : (pushforwardBaseChange w).app (dual f W D) ≫ (pushforward f).map a.hom ≫
      counit f W D = (pullback g).map (counit f W D) ≫ b.hom) :
    a = transport D w b := by
  have := affineChange_iso (IsPullback.of_horiz_isIso w) (dual f W D)
  apply Iso.ext
  apply (bijective f W D ((pullback p).obj (dual f W D))).1
  exact (cancel_epi ((pushforwardBaseChange w).app (dual f W D))).mp
    (h.trans (transport_counit D w b).symm)

section Trace

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [f.IsOver (Spec (.of k))] {n : ℕ}

/-- The action on cohomology computed on the base using the affine direct image. -/
def viaDirectImage [R.IsQuasicoherent] (a : (pullback p).obj R ≅ R)
    (x : Cohomology R n) : Cohomology R n :=
  leray f k R n (cohomologyMapBaseLinear k X
    ((pushforwardBaseChange w).app R ≫ (pushforward f).map a.hom) n
    (g.cohomologyPullback ((pushforward f).obj R) n ((leray f k R n).symm x)))

omit [IsFinite f] [QuasiSeparatedSpace Y] [IsIso p] [IsIso g] [IsLocallyNoetherian X]
    [W.IsQuasicoherent] in
theorem pull_natural {A B : X.Modules} (c : A ⟶ B) (x : Cohomology A n) :
    cohomologyMapBaseLinear k X ((pullback g).map c) n (g.cohomologyPullback A n x) =
      g.cohomologyPullback B n (cohomologyMapBaseLinear k X c n x) := by
  simp only [cohomologyMapBaseLinear_apply, ← cohomologyMapLinear_apply,
    coe_cohomologyMapLinear, Scheme.Hom.cohomologyPullback_cohomologyMap]

/-- A trace-preserving automorphism on the base induces trace-preserving transport
upstairs, using the direct-image realization of cohomology. -/
theorem transport_trace (b : (pullback g).obj W ≅ W) (tr : Cohomology W n →ₗ[k] k)
    (hb : ∀ y, tr (cohomologyMapBaseLinear k X b.hom n (g.cohomologyPullback W n y)) = tr y)
    (x : Cohomology (dual f W D) n) :
    inducedTrace f (counit f W D) tr
      (viaDirectImage (k := k) w (transport D w b) x) =
        inducedTrace f (counit f W D) tr x := by
  simp only [inducedTrace, viaDirectImage, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  have e := congrArg (fun a ↦ cohomologyMapBaseLinear k X a n) (transport_counit D w b)
  rw [← Category.assoc] at e
  simp only [cohomologyMapBaseLinear_comp] at e
  rw [cohomologyMapBaseLinear_comp, LinearMap.comp_apply]
  have h := LinearMap.congr_fun e
    (g.cohomologyPullback ((pushforward f).obj (dual f W D)) n ((leray f k (dual f W D) n).symm x))
  simp only [LinearMap.comp_apply] at h
  rw [h, pull_natural, hb]

end Trace

end Surfaces.Eff.FiniteDuality
