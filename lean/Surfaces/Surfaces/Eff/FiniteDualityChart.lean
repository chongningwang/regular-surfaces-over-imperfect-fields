/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.Algebra.Category.ModuleCat.CoextendScalars
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Restriction

/-! # The affine charts of the right adjoint to pushforward -/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules Opposite
namespace Surfaces.Eff.FiniteDuality
universe u
variable {X Y : Scheme.{u}}

variable {U : X.Opens} (h : IsAffineOpen U)

/-- The tilde–sections counit transported to an affine open. -/
def chart (h : IsAffineOpen U) :
    sectionsFunctor U ⋙ tilde.functor _ ⟶ restrictFunctor h.fromSpec :=
  Functor.whiskerRight h.restrictFromSpecCompModuleSpecΓFunctorIso.inv _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ fromTildeΓNatTrans ≫ (Functor.rightUnitor _).hom

instance (Q : X.Modules) [Q.IsQuasicoherent] : IsIso ((chart h).app Q) := by
  dsimp [chart]
  simp only [Category.id_comp, Category.comp_id]
  have : IsIso ((tilde.functor Γ(X, U)).map
      (h.restrictFromSpecCompModuleSpecΓFunctorIso.inv.app Q)) :=
    ((tilde.functor Γ(X, U)).mapIso
      (h.restrictFromSpecCompModuleSpecΓFunctorIso.app Q).symm).isIso_hom
  exact IsIso.comp_isIso' this
    (isIso_fromTildeΓ_of_isQuasicoherent ((restrictFunctor h.fromSpec).obj Q))

/-- On an affine chart a map out of a quasi-coherent module is determined by its
map on sections. The target need not be quasi-coherent. -/
def chartHom (h : IsAffineOpen U) (Q : X.Modules) [Q.IsQuasicoherent]
    (N : (Spec Γ(X, U)).Modules) :
    ((restrictFunctor h.fromSpec).obj Q ⟶ N) ≃
      ((sectionsFunctor U).obj Q ⟶ moduleSpecΓFunctor.obj N) :=
  (Iso.homCongr (asIso ((chart h).app Q)).symm (Iso.refl N)).trans
    (tilde.adjunction.homEquiv _ _)

theorem chartHom_natural {P Q : X.Modules} [P.IsQuasicoherent] [Q.IsQuasicoherent]
    {N : (Spec Γ(X, U)).Modules} (a : P ⟶ Q) (b : (restrictFunctor h.fromSpec).obj Q ⟶ N) :
    chartHom h P N ((restrictFunctor h.fromSpec).map a ≫ b) =
      (sectionsFunctor U).map a ≫ chartHom h Q N b := by
  simp only [chartHom, Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv, asIso_hom,
    Iso.refl_hom, Category.comp_id]
  rw [← Category.assoc, ← (chart h).naturality, Category.assoc]
  exact tilde.adjunction.homEquiv_naturality_left _ _

def overIso (h : IsAffineOpen U) :
    SheafOfModules.overFunctor X.ringCatSheaf U ⋙
      ((overEquiv U).trans (restrictEquivalence h.isoSpec.symm)).functor ≅
        restrictFunctor h.fromSpec :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (restrictEquivalence_functor h.isoSpec.symm)) ≪≫
    Functor.isoWhiskerRight (overFunctorEquiv U) (restrictFunctor h.isoSpec.inv) ≪≫
    (restrictFunctorComp h.isoSpec.inv U.ι).symm

abbrev Local (U : X.Opens) (Q W : X.Modules) := Q.over U ⟶ W.over U

def localEquiv (h : IsAffineOpen U) (Q W : X.Modules) [Q.IsQuasicoherent] :
    Local U Q W ≃ ((sectionsFunctor U).obj Q ⟶ (sectionsFunctor U).obj W) :=
  ((overEquiv U).trans (restrictEquivalence h.isoSpec.symm)).fullyFaithfulFunctor.homEquiv.trans <|
    (Iso.homCongr ((overIso h).app Q) ((overIso h).app W)).trans <|
      (chartHom h Q _).trans <| Iso.homCongr (Iso.refl _)
        (h.restrictFromSpecCompModuleSpecΓFunctorIso.app W)

theorem localEquiv_natural {P Q W : X.Modules} [P.IsQuasicoherent] [Q.IsQuasicoherent]
    (a : P ⟶ Q) (b : Local U Q W) :
    localEquiv h P W (a.over U ≫ b) = (sectionsFunctor U).map a ≫ localEquiv h Q W b := by
  simp only [localEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    Functor.FullyFaithful.homEquiv_apply, Functor.map_comp]
  have e := (overIso h).inv.naturality a
  simp only [Category.assoc]
  erw [← reassoc_of% e, chartHom_natural, Category.assoc]

def toChart (h : IsAffineOpen U) (Q : X.Modules) [Q.IsQuasicoherent]
    (M : ModuleCat.{u} Γ(X, U)) :
    (Q ⟶ (pushforward h.fromSpec).obj (tilde M)) ≃ ((sectionsFunctor U).obj Q ⟶ M) :=
  ((restrictAdjunction h.fromSpec).homEquiv _ _).symm.trans <|
    (chartHom h Q _).trans <| Iso.homCongr (Iso.refl _) (tilde.toTildeΓNatIso.app M).symm

theorem toChart_natural {P Q : X.Modules} [P.IsQuasicoherent] [Q.IsQuasicoherent]
    {M : ModuleCat.{u} Γ(X, U)} (a : P ⟶ Q) (b : Q ⟶ (pushforward h.fromSpec).obj (tilde M)) :
    toChart h P M (a ≫ b) = (sectionsFunctor U).map a ≫ toChart h Q M b := by
  simp only [toChart, Equiv.trans_apply, Adjunction.homEquiv_naturality_left_symm,
    chartHom_natural]
  erw [Iso.homCongr_apply, Iso.homCongr_apply, Iso.refl_inv, Iso.refl_inv,
    Category.id_comp]

variable (f : Y ⟶ X) [IsAffineHom f] (W : X.Modules)

/-- Direct image of the coextended module from the inverse image of an affine open. -/
def piece (h : IsAffineOpen U) : Y.Modules :=
  (pushforward (h.preimage f).fromSpec).obj
    (tilde ((ModuleCat.coextendScalars (f.app U).hom).obj ((sectionsFunctor U).obj W)))

instance [QuasiSeparatedSpace Y] : (piece f W h).IsQuasicoherent := by
  unfold piece
  infer_instance

/-- A map to a chart object represents a local map downstairs. -/
def pieceEquiv (h : IsAffineOpen U) (Q : Y.Modules) [Q.IsQuasicoherent] :
    (Q ⟶ piece f W h) ≃ Local U ((pushforward f).obj Q) W :=
  (toChart (h.preimage f) Q _).trans <|
    ((ModuleCat.restrictCoextendScalarsAdj (f.app U).hom).homEquiv
      ((sectionsFunctor (f ⁻¹ᵁ U)).obj Q) ((sectionsFunctor U).obj W)).symm.trans <|
        (localEquiv h ((pushforward f).obj Q) W).symm

theorem pieceEquiv_apply {Q : Y.Modules} [Q.IsQuasicoherent] (b : Q ⟶ piece f W h) :
    localEquiv h _ W (pieceEquiv f W h Q b) =
      ((ModuleCat.restrictCoextendScalarsAdj (f.app U).hom).homEquiv
        ((sectionsFunctor (f ⁻¹ᵁ U)).obj Q) ((sectionsFunctor U).obj W)).symm
          (toChart (h.preimage f) Q _ b) :=
  (localEquiv h ((pushforward f).obj Q) W).apply_symm_apply _

theorem pieceEquiv_natural {P Q : Y.Modules} [P.IsQuasicoherent] [Q.IsQuasicoherent]
    (a : P ⟶ Q) (b : Q ⟶ piece f W h) :
    pieceEquiv f W h P (a ≫ b) = ((pushforward f).map a).over U ≫ pieceEquiv f W h Q b := by
  apply (localEquiv h _ W).injective
  rw [localEquiv_natural]
  rw [pieceEquiv_apply, pieceEquiv_apply]
  erw [toChart_natural (h.preimage f) a b,
    Adjunction.homEquiv_naturality_left_symm]
  rfl

end Surfaces.Eff.FiniteDuality
