/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MuSplitting
public import Surfaces.Eff.FinitePairing

/-! # Natural splittings from a retraction on the structure sheaf -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

open Surfaces.Red Surfaces.Eff.FiniteDuality

namespace Surfaces.Eff.QuotientTrace

universe u


open CategoryTheory.Functor.LaxMonoidal
open scoped TensorProduct

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- A normalized functional on the finite algebra. -/
structure Split where
  map : algebraSheaf f ⟶ 𝟙_ X.Modules
  one : ∀ U : X.Opens, map.app U (1 : Γ(Y, f ⁻¹ᵁ U)) = (1 : Γ(X, U))

def splitOfUnit (r : (pushforward f).obj ((pullback f).obj (𝟙_ X.Modules)) ⟶ 𝟙_ X.Modules)
    (hr : (pullbackPushforwardAdjunction f).unit.app _ ≫ r = 𝟙 _) : Split f where
  map := (pushforward f).map (pullbackObjUnitIso f).inv ≫ r
  one U := by
    let e := (pushforward f).mapIso (pullbackObjUnitIso f)
    have eq : e.hom.app U (f.pullbackSections (𝟙_ X.Modules) U (1 : Γ(X, U))) =
        (1 : Γ(Y, f ⁻¹ᵁ U)) := (unit_pull f U 1).trans (map_one (f.app U).hom)
    rw [← eq]
    erw [f.pullbackSections_apply (𝟙_ X.Modules) U (1 : Γ(X, U))]
    have h : (pullbackPushforwardAdjunction f).unit.app _ ≫ e.hom ≫ e.inv ≫ r = 𝟙 _ := by
      rw [e.hom_inv_id_assoc, hr]
    exact ConcreteCategory.congr_hom (congrArg (fun a ↦ Hom.app a U) h) (1 : Γ(X, U))

variable {f} [IsAffineHom f] (s : Split f) (M : X.Modules) [M.IsQuasicoherent]

def Split.ret : (pushforward f).obj ((pullback f).obj M) ⟶ M :=
  inv (projection f M) ≫ (s.map ⊗ₘ 𝟙 M) ≫ (λ_ M).hom

theorem Split.ret_unit : (pullbackPushforwardAdjunction f).unit.app M ≫ s.ret M = 𝟙 M := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  let z := μ (sectionsFunctor U) (algebraSheaf f) M
    ((1 : Γ(Y, f ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U)] x)
  have p : (projection f M).app U z = f.pullbackSections M U x :=
    (projection_tmul f M U 1 x).trans (one_smul Γ(Y, f ⁻¹ᵁ U) (f.pullbackSections M U x))
  have a : projection f M ≫ s.ret M = (s.map ⊗ₘ 𝟙 M) ≫ (λ_ M).hom := by
    rw [ret, IsIso.hom_inv_id_assoc]
  refine (congrArg ((s.ret M).app U) ((f.pullbackSections_apply M U x).symm.trans p.symm)).trans ?_
  refine (ConcreteCategory.congr_hom (congrArg (fun b ↦ Hom.app b U) a) z).trans ?_
  refine (congrArg ((λ_ M).hom.app U) (tensor_map_app s.map (𝟙 M) U
    (1 : Γ(Y, f ⁻¹ᵁ U)) x)).trans ?_
  rw [s.one]
  have e := leftUnitor_hom_app_tmulRight (L := M) (1 : Γ(X, U)) x
  erw [tmulRight_apply] at e
  exact e.trans (one_smul Γ(X, U) x)

theorem Split.natural {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (a : M ⟶ N) :
    (pushforward f).map ((pullback f).map a) ≫ s.ret N = s.ret M ≫ a := by
  rw [← cancel_epi (projection f M), ← Category.assoc, ← projection_natural, Category.assoc,
    ret, ret]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, ← leftUnitor_naturality]
  simp only [tensorHom_def, whiskerLeft_id, Category.comp_id, whisker_exchange_assoc]

end Surfaces.Eff.QuotientTrace
