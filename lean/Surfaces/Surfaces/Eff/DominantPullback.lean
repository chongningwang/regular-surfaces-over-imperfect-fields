/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AlphaCover

/-! # Cartier pullback along a dominant morphism

The comparison of rational trivializations also works for a nontrivial
extension of function fields. Nonvanishing follows by pulling back a local
frame over a dense affine open.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Surfaces.Red.Modification Surfaces.Red.Canonical Scheme.Modules
open WeilDivisor
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
  (f : X ⟶ Y) [IsDominant f]

section

variable [∀ t : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (t : X))]
  [∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y))]
  {D : SchemeWeilDivisor Y} {R : SchemeWeilDivisor X}

theorem transported_ne_zero {U : Y.Opens} [Nonempty U] (hu : IsAffineOpen U)
    [D.sheaf.IsQuasicoherent] (e : (Scheme.Modules.pullback f).obj D.sheaf ≅ R.sheaf)
    (hr : R.IsLocallyPrincipal) (s : Γ(D.sheaf, U))
    (gen : ∀ t : Γ(D.sheaf, U), ∃ r : Γ(Y, U), r • s = t) :
    value R.sheafι (f ⁻¹ᵁ U) (transport f e U s) ≠ 0 := by
  obtain ⟨W, hw, min⟩ := local_generator hr (genericPoint X)
  let T := W ⊓ f ⁻¹ᵁ U
  have hx : genericPoint X ∈ T := ⟨hw, Scheme.genericPoint_mem _⟩
  obtain ⟨_, ⟨V, hv, rfl⟩, mem, sub⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx T.isOpen
  replace hv : IsAffineOpen V := hv
  have : Nonempty V := ⟨⟨_, mem⟩⟩
  have le : V ≤ f ⁻¹ᵁ U := fun _ m ↦ (sub m).2
  obtain ⟨t, nz, -⟩ := min V (fun _ m ↦ (sub m).1)
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app V)).2 t
  obtain ⟨r, rfl⟩ := pullback_generator f hu hv le s gen w
  have mul : value R.sheafι V t = X.germToFunctionField V r *
      value R.sheafι (f ⁻¹ᵁ U) (transport f e U s) := by
    rw [← hw, Hom.app_smul, value_smul, Scheme.Hom.pullbackSectionsLE_apply, natural, value_res]
    rfl
  exact right_ne_zero_of_mul (mul ▸ nz)

theorem dominant_scalar [IsNormalScheme Y] (Q : Scheme.CartierDivisor Y)
    (hr : R.IsLocallyPrincipal) [Q.toWeilDivisor.sheaf.IsQuasicoherent]
    (e : (Scheme.Modules.pullback f).obj Q.toWeilDivisor.sheaf ≅ R.sheaf) :
    ∃ c : X.functionFieldˣ, ∀ (V : Y.Opens) [Nonempty V] (t : Γ(Q.toWeilDivisor.sheaf, V)),
      value R.sheafι (f ⁻¹ᵁ V) (transport f e V t) =
        f.functionFieldMap.hom (value Q.toWeilDivisor.sheafι V t) * c := by
  obtain ⟨a, eq⟩ := exists_isLocalEquationAt Q (genericPoint Y)
  obtain ⟨V, hv, he⟩ := isLocalEquationAt_iff.mp eq
  obtain ⟨_, ⟨U, hu, rfl⟩, mem, le⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hv V.isOpen
  have : Nonempty V := ⟨⟨_, hv⟩⟩
  have : Nonempty U := ⟨⟨_, mem⟩⟩
  obtain ⟨s, hs, gen⟩ := equation_generator Q (U := U) a (rationalUnitClass_eq_of_le le he)
  have nz := hs.symm ▸ (inv_ne_zero a.ne_zero)
  have nz' := transported_ne_zero f (U := U) hu e hr s gen
  let c := value R.sheafι (f ⁻¹ᵁ U) (transport f e U s) /
    f.functionFieldMap.hom (value Q.toWeilDivisor.sheafι U s)
  have nc : c ≠ 0 := div_ne_zero nz'
    ((map_ne_zero_iff f.functionFieldMap.hom f.functionFieldMap.hom.injective).mpr nz)
  refine ⟨Units.mk0 c nc, fun V _ t ↦ ?_⟩
  rw [transport_ratio f e U s nz, map_div₀, Units.val_mk0]
  unfold c
  rw [div_mul_eq_mul_div, mul_div_assoc]

theorem dominant_orders [IsNormalScheme Y] (Q : Scheme.CartierDivisor Y)
    (hr : R.IsLocallyPrincipal)
    (e : (Scheme.Modules.pullback f).obj Q.toWeilDivisor.sheaf ≅ R.sheaf) :
    ∃ c : X.functionFieldˣ, ∀ (i : CodimensionOnePoint X) (a : Y.functionFieldˣ),
      Q.IsLocalEquationAt (f (i : X)) a →
      R i + X.ord (c : X.functionField) (i : X) =
        X.ord (f.functionFieldMap.hom (a : Y.functionField)) (i : X) := by
  have : Q.toWeilDivisor.sheaf.IsQuasicoherent :=
    (_root_.SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
      (Canonical.Normal.sheafIsoToWeilDivisor Q) (by infer_instance)
  obtain ⟨c, scalar⟩ := dominant_scalar f Q hr e
  refine ⟨c, fun i a eq ↦ ?_⟩
  obtain ⟨V, hv, he⟩ := isLocalEquationAt_iff.mp eq
  obtain ⟨_, ⟨U, hu, rfl⟩, mem, le⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hv V.isOpen
  have : Nonempty V := ⟨⟨_, hv⟩⟩
  have : Nonempty U := ⟨⟨_, mem⟩⟩
  obtain ⟨s, hs, gen⟩ := equation_generator Q (U := U) a (rationalUnitClass_eq_of_le le he)
  have eq := order_of_generator f (U := U) hu e hr s gen i mem
  have nz := (map_ne_zero_iff f.functionFieldMap.hom f.functionFieldMap.hom.injective).mpr a.ne_zero
  rw [scalar, hs, map_inv₀, Scheme.ord_mul (inv_ne_zero nz) c.ne_zero, Scheme.ord_inv] at eq
  omega

end

theorem dominant_pullback [IsNormalScheme X] [IsNormalScheme Y] (Q : Scheme.CartierDivisor Y) :
    ∃ P : Scheme.CartierDivisor X, P.toLineBundleClass = LineBundleClass.pullback f
        Q.toLineBundleClass ∧
      ∀ (i : CodimensionOnePoint X) (a : Y.functionFieldˣ), Q.IsLocalEquationAt (f (i : X)) a →
        P.toWeilDivisor i = X.ord (f.functionFieldMap.hom (a : Y.functionField)) (i : X) := by
  have (i : CodimensionOnePoint X) : IsDiscreteValuationRing (X.presheaf.stalk (i : X)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  have (i : CodimensionOnePoint Y) : IsDiscreteValuationRing (Y.presheaf.stalk (i : Y)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  obtain ⟨R, hr⟩ := toLineBundleClass_surjective (LineBundleClass.pullback f Q.toLineBundleClass)
  have eq : R.toLineBundleClass =
      LineBundleClass.pullback f (LineBundleClass.mk Q.toInvertibleSheaf) := by
    rw [hr]
    congr 1
    rw [toLineBundleClass_eq_mk_iff, toInvertibleSheaf_obj]
    exact ⟨Iso.refl _⟩
  rw [LineBundleClass.pullback_mk, toLineBundleClass_eq_mk_iff,
    InvertibleSheaf.pullback_obj_obj, toInvertibleSheaf_obj] at eq
  obtain ⟨a⟩ := eq
  let e := (Scheme.Modules.pullback f).mapIso (Canonical.Normal.sheafIsoToWeilDivisor Q).symm ≪≫
    a.symm ≪≫ Canonical.Normal.sheafIsoToWeilDivisor R
  obtain ⟨c, hc⟩ := dominant_orders f Q (isLocallyPrincipal_toWeilDivisor R) e
  let P := R + Scheme.principalCartierDivisor X c
  refine ⟨P, ?_, fun i b hb ↦ ?_⟩
  · unfold P
    rw [toLineBundleClass_add, toLineBundleClass_principalCartierDivisor, mul_one, hr]
  unfold P
  erw [← toWeilDivisorHom_apply, map_add, toWeilDivisorHom_apply, toWeilDivisorHom_apply,
    toWeilDivisor_principalCartierDivisor (Additive.ofMul c)]
  change coeff (R.toWeilDivisor + _) i = _
  rw [coeff_add, OrderSystem.coeff_principalDivisor, OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_apply]
  exact hc i b hb

end Surfaces.Eff
