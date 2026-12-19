/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Resolution.Strict
public import Surfaces.Red.Canonical.Glue
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic

/-! # Pullback of sections on the isomorphism locus -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules

namespace Surfaces.Red.Modification

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

private theorem open_sections [IsOpenImmersion f] (M : Y.Modules)
    (U : Y.Opens) (le : U ≤ f.opensRange) : Function.Bijective (f.pullbackSections M U) := by
  have h := isIso_pullbackPushforwardAdjunction_homEquiv_app f M _ (𝟙 _) U le
  erw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id, Category.comp_id] at h
  have bij := ConcreteCategory.bijective_of_isIso
    (((pullbackPushforwardAdjunction f).unit.app M).app U)
  constructor
  · intro x y eq
    rw [Scheme.Hom.pullbackSections_apply, Scheme.Hom.pullbackSections_apply] at eq
    exact bij.1 eq
  intro y
  obtain ⟨x, hx⟩ := bij.2 y
  exact ⟨x, (Scheme.Hom.pullbackSections_apply _ _ _ _).trans hx⟩

/-- Pullback on sections is bijective over any open where the morphism is an isomorphism. -/
theorem bijective_sections (M : Y.Modules) (U : Y.Opens) [IsIso (f ∣_ U)] :
    Function.Bijective (f.pullbackSections M U) := by
  let j := (f ⁻¹ᵁ U).ι
  have eq : j ≫ f = (f ∣_ U) ≫ U.ι := (morphismRestrict_ι f U).symm
  have : IsOpenImmersion (j ≫ f) := by rw [eq]; infer_instance
  have le : U ≤ (j ≫ f).opensRange := by
    have : Set.range ⇑(j ≫ f) = (U : Set Y) := by
      rw [eq, Scheme.Hom.comp_base, TopCat.coe_comp, (f ∣_ U).surjective.range_comp]
      exact U.range_ι
    exact fun y hy ↦ show y ∈ Set.range ⇑(j ≫ f) from this.symm ▸ hy
  have hj := open_sections j ((pullback f).obj M) (f ⁻¹ᵁ U) (by simp [j])
  have h := (ConcreteCategory.bijective_of_isIso
    (((pullbackComp j f).inv.app M).app ((j ≫ f) ⁻¹ᵁ U))).comp (open_sections (j ≫ f) M U le)
  constructor
  · intro x y he
    apply h.1
    simp only [Function.comp_apply, Scheme.Hom.pullbackSections_comp, he]
    rfl
  intro y
  obtain ⟨x, hx⟩ := h.2 (j.pullbackSections _ _ y)
  rw [Function.comp_apply, Scheme.Hom.pullbackSections_comp] at hx
  exact ⟨x, hj.1 hx⟩

open Canonical

variable [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  [∀ t : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (t : X))]
  [∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y))]
  {D : SchemeWeilDivisor Y} {R : SchemeWeilDivisor X}

theorem injective_value (B : SchemeWeilDivisor Y) (U : Y.Opens) [Nonempty U] :
    Function.Injective (value B.sheafι U) := fun _ _ h ↦
  B.sheafι_app_injective U ((Scheme.rationalFunctionsEquiv U).injective h)

variable (e : (pullback f).obj D.sheaf ≅ R.sheaf)

@[expose] def transport (U : Y.Opens) (s : Γ(D.sheaf, U)) : Γ(R.sheaf, f ⁻¹ᵁ U) :=
  e.hom.app _ (f.pullbackSections D.sheaf U s)

theorem transport_bijective (U : Y.Opens) [IsIso (f ∣_ U)] :
    Function.Bijective (transport f e U) :=
  (ConcreteCategory.bijective_of_isIso (e.hom.app (f ⁻¹ᵁ U))).comp
    (bijective_sections f D.sheaf U)

variable [IsDominant f]

theorem transport_res {U V : Y.Opens} [Nonempty U] [Nonempty V] (i : V ⟶ U)
    (s : Γ(D.sheaf, U)) :
    value R.sheafι (f ⁻¹ᵁ V) (transport f e V (D.sheaf.presheaf.map i.op s)) =
      value R.sheafι (f ⁻¹ᵁ U) (transport f e U s) := by
  unfold transport
  rw [← Scheme.Hom.pullbackSections_restrict, natural, value_res]

theorem transport_smul (U : Y.Opens) [Nonempty U] (r : Γ(Y, U)) (s : Γ(D.sheaf, U)) :
    value R.sheafι (f ⁻¹ᵁ U) (transport f e U (r • s)) =
      f.functionFieldMap.hom (Y.germToFunctionField U r) *
        value R.sheafι (f ⁻¹ᵁ U) (transport f e U s) := by
  unfold transport
  rw [map_smulₛₗ, Hom.app_smul, value_smul]
  exact congrArg (· * _) (ConcreteCategory.congr_hom
    (f.germToFunctionField_functionFieldMap U).symm r)

/-- A choice of isomorphism changes the rational trivialization by a single
scalar, independent of the open and section. -/
theorem transport_ratio (U : Y.Opens) [Nonempty U] (s : Γ(D.sheaf, U))
    (nz : value D.sheafι U s ≠ 0) (V : Y.Opens) [Nonempty V] (t : Γ(D.sheaf, V)) :
    value R.sheafι (f ⁻¹ᵁ V) (transport f e V t) =
      f.functionFieldMap.hom (value D.sheafι V t / value D.sheafι U s) *
        value R.sheafι (f ⁻¹ᵁ U) (transport f e U s) := by
  let c := value D.sheafι V t / value D.sheafι U s
  obtain ⟨T, ht, b, hb⟩ := Y.presheaf.exists_germ_eq c
  let W := U ⊓ V ⊓ T
  have : Nonempty W :=
    ⟨⟨genericPoint Y, ⟨Scheme.genericPoint_mem U, Scheme.genericPoint_mem V⟩, ht⟩⟩
  let i := homOfLE (show W ≤ U from inf_le_left.trans inf_le_left)
  let j := homOfLE (show W ≤ V from inf_le_left.trans inf_le_right)
  let l := homOfLE (show W ≤ T from inf_le_right)
  let r := Y.presheaf.map l.op b
  have hr : Y.germToFunctionField W r = c :=
    (Y.presheaf.germ_res_apply l _ (Scheme.genericPoint_mem W) b).trans hb
  have eq : D.sheaf.presheaf.map j.op t = r • D.sheaf.presheaf.map i.op s := by
    apply injective_value D W
    rw [value_smul, hr, value_res, value_res]
    exact (div_mul_cancel₀ _ nz).symm
  rw [← transport_res f e j, eq, transport_smul, hr, transport_res]

end Surfaces.Red.Modification
