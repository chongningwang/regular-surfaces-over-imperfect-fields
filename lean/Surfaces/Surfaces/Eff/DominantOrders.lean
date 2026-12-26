/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.UniformCartierPullback

/-! # Pulling local Cartier equations along dominant morphisms of normal schemes -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open WeilDivisor Surfaces.Red Modification Canonical
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

namespace Surfaces.Eff.Parts

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
  [IsNormalScheme X] [IsNormalScheme Y] (f : X ⟶ Y) [IsDominant f]

@[expose] def Pulls (Q : Scheme.CartierDivisor Y) (P : Scheme.CartierDivisor X) : Prop :=
  ∀ x : X, ∀ a : Y.functionFieldˣ, Q.IsLocalEquationAt (f x) a →
    P.IsLocalEquationAt x (Units.map f.functionFieldMap.hom a)

section
variable [dx : ∀ t : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (t : X))]
  [dy : ∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y))]
  {R : SchemeWeilDivisor X}

private theorem generator_scalar (Q : Scheme.CartierDivisor Y)
    [Q.toWeilDivisor.sheaf.IsQuasicoherent] (hr : R.IsLocallyPrincipal)
    (e : (pullback f).obj Q.toWeilDivisor.sheaf ≅ R.sheaf) :
    ∃ c : X.functionFieldˣ, ∀ (V : Y.Opens) [Nonempty V] (t : Γ(Q.toWeilDivisor.sheaf, V)),
      value R.sheafι (f ⁻¹ᵁ V) (transport f e V t) =
        f.functionFieldMap.hom (value Q.toWeilDivisor.sheafι V t) * (c : X.functionField) := by
  let x := genericPoint X
  obtain ⟨a, ha⟩ := exists_isLocalEquationAt Q (f x)
  obtain ⟨V, hv, he⟩ := isLocalEquationAt_iff.mp ha
  obtain ⟨_, ⟨U, hu, rfl⟩, mem, le⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hv V.isOpen
  have : Nonempty V := ⟨⟨_, hv⟩⟩
  have : Nonempty U := ⟨⟨_, mem⟩⟩
  obtain ⟨s, hs, gen⟩ := equation_generator Q (U := U) a (rationalUnitClass_eq_of_le le he)
  have nz : value Q.toWeilDivisor.sheafι U s ≠ 0 := by rw [hs]; exact inv_ne_zero a.ne_zero
  obtain ⟨W, hw, min⟩ := local_generator hr x
  let T := W ⊓ f ⁻¹ᵁ U
  obtain ⟨_, ⟨A, hA, rfl⟩, m, sub⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ T from ⟨hw, mem⟩) T.isOpen
  have : Nonempty A := ⟨⟨_, m⟩⟩
  obtain ⟨t, nt, -⟩ := min A (fun _ h ↦ (sub h).1)
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app A)).2 t
  obtain ⟨r, rfl⟩ := pullback_generator f hu hA (fun _ h ↦ (sub h).2) s gen w
  let z := value R.sheafι (f ⁻¹ᵁ U) (transport f e U s)
  have mul : value R.sheafι A t = X.germToFunctionField A r * z := by
    rw [← hw, Hom.app_smul, value_smul, Scheme.Hom.pullbackSectionsLE_apply, natural, value_res]
    rfl
  rw [mul] at nt
  have nc := div_ne_zero (right_ne_zero_of_mul nt)
    ((map_ne_zero_iff f.functionFieldMap.hom f.functionFieldMap.hom.injective).mpr nz)
  refine ⟨Units.mk0 _ nc, fun B _ b ↦ ?_⟩
  rw [transport_ratio f e U s nz, map_div₀, Units.val_mk0, div_mul_eq_mul_div, mul_div_assoc]

private theorem dominant_orders (Q : Scheme.CartierDivisor Y)
    (hr : R.IsLocallyPrincipal) (e : (pullback f).obj Q.toWeilDivisor.sheaf ≅ R.sheaf) :
    ∃ c : X.functionFieldˣ, ∀ (i : CodimensionOnePoint X) (a : Y.functionFieldˣ),
      Q.IsLocalEquationAt (f (i : X)) a →
      R i + X.ord (c : X.functionField) (i : X) =
        X.ord (f.functionFieldMap.hom (a : Y.functionField)) (i : X) := by
  have : Q.toWeilDivisor.sheaf.IsQuasicoherent :=
    (_root_.SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
      (Canonical.Normal.sheafIsoToWeilDivisor Q) (by infer_instance)
  obtain ⟨c, scalar⟩ := generator_scalar f Q hr e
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

omit [IsNormalScheme Y] [AlgebraicGeometry.IsNoetherian Y] in
private theorem pulls_of_coeff (Q : Scheme.CartierDivisor Y) (P : Scheme.CartierDivisor X)
    (h : ∀ (i : CodimensionOnePoint X) (a : Y.functionFieldˣ), Q.IsLocalEquationAt (f (i : X)) a →
      P.toWeilDivisor i = X.ord (f.functionFieldMap.hom (a : Y.functionField)) (i : X)) :
    Pulls f Q P := by
  intro x a ha
  obtain ⟨U, hu, he⟩ := isLocalEquationAt_iff.mp ha
  obtain ⟨b, hb⟩ := exists_isLocalEquationAt P x
  obtain ⟨V, hv, ve⟩ := isLocalEquationAt_iff.mp hb
  let W := (f ⁻¹ᵁ U) ⊓ V
  have hw : x ∈ W := ⟨hu, hv⟩
  have : Nonempty U := ⟨⟨_, hu⟩⟩
  have : Nonempty V := ⟨⟨_, hv⟩⟩
  have : Nonempty W := ⟨⟨_, hw⟩⟩
  apply isLocalEquationAt_iff.mpr
  refine ⟨W, hw, Eq.trans ?_ (rationalUnitClass_eq_of_le (V := V) inf_le_right ve)⟩
  apply SchemeWeilDivisor.rationalUnitClass_eq_of_forall_orderAt_eq (fun _ _ ↦ inferInstance)
  intro i hi
  rw [SchemeWeilDivisor.orderAt_apply, SchemeWeilDivisor.orderAt_apply]
  exact (h i a (isLocalEquationAt_of_rationalUnitClass_eq he hi.1)).symm.trans
    (coeff_toWeilDivisor_eq_ord P i hi.2 b ve)

/-- The local equations of a Cartier divisor pull back along any dominant map. -/
theorem dominant_pullback (Q : Scheme.CartierDivisor Y) :
    ∃ P : Scheme.CartierDivisor X, Pulls f Q P ∧
      P.toLineBundleClass = LineBundleClass.pullback f Q.toLineBundleClass := by
  have (i : CodimensionOnePoint X) : IsDiscreteValuationRing (X.presheaf.stalk (i : X)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  have (i : CodimensionOnePoint Y) : IsDiscreteValuationRing (Y.presheaf.stalk (i : Y)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  obtain ⟨R, hr⟩ := toLineBundleClass_surjective (LineBundleClass.pullback f Q.toLineBundleClass)
  have eq : R.toLineBundleClass =
      LineBundleClass.pullback f (LineBundleClass.mk Q.toInvertibleSheaf) := by
    rw [hr]
    congr 1
    rw [Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff, toInvertibleSheaf_obj]
    exact ⟨Iso.refl _⟩
  rw [LineBundleClass.pullback_mk, Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff,
    InvertibleSheaf.pullback_obj_obj, toInvertibleSheaf_obj] at eq
  obtain ⟨a⟩ := eq
  let e := (Scheme.Modules.pullback f).mapIso (Canonical.Normal.sheafIsoToWeilDivisor Q).symm ≪≫
    a.symm ≪≫ Canonical.Normal.sheafIsoToWeilDivisor R
  obtain ⟨c, hc⟩ := dominant_orders f Q (isLocallyPrincipal_toWeilDivisor R) e
  let P := R + Scheme.principalCartierDivisor X c
  refine ⟨P, ?_, ?_⟩
  · apply pulls_of_coeff
    intro i b hb
    unfold P
    erw [← toWeilDivisorHom_apply, map_add, toWeilDivisorHom_apply, toWeilDivisorHom_apply,
      toWeilDivisor_principalCartierDivisor (Additive.ofMul c)]
    change coeff (R.toWeilDivisor + _) i = _
    rw [coeff_add, OrderSystem.coeff_principalDivisor, OrderSystem.ofScheme_ord,
      SchemeWeilDivisor.orderAt_apply]
    exact hc i b hb
  unfold P
  rw [toLineBundleClass_add, toLineBundleClass_principalCartierDivisor, mul_one, hr]

omit [IsNormalScheme X] in
/-- Regularity after dividing by a local equation can be checked at
the codimension one generizations, even at a singular centre. -/
theorem order_transport {Q : Scheme.CartierDivisor Y} {U : Y.Opens} {w : Y.functionField}
    (h : HasOrder U Q.toWeilDivisor w) (i : CodimensionOnePoint X) (hi : f (i : X) ∈ U)
    (a : Y.functionFieldˣ) (ha : Q.IsLocalEquationAt (f (i : X)) a)
    (nz : f.functionFieldMap.hom w ≠ 0) :
    X.ord (f.functionFieldMap.hom a.val) (i : X) ≤
      X.ord (f.functionFieldMap.hom w) (i : X) := by
  have nw : w ≠ 0 := fun e ↦ nz (by rw [e, map_zero])
  obtain ⟨V, hv, he⟩ := isLocalEquationAt_iff.mp ha
  have : Nonempty V := ⟨⟨_, hv⟩⟩
  have reg : ∃ r : Y.presheaf.stalk (f (i : X)), algebraMap _ Y.functionField r = w / a.val := by
    apply Scheme.exists_algebraMap_stalk_eq_of_forall_ord_nonneg
    intro j hj
    rw [Scheme.ord_div _ nw a.ne_zero, sub_nonneg,
      ← coeff_toWeilDivisor_eq_ord Q j (hj.mem_open V.isOpen hv) a he]
    exact h nw j (hj.mem_open U.isOpen hi)
  obtain ⟨r, hr⟩ := reg
  have nn := Scheme.ord_algebraMap_stalk_nonneg i.property (specializes_refl _) (f.stalkMap i r)
  rw [← f.functionFieldMap_algebraMap_stalk, hr, map_div₀, Scheme.ord_div _ nz
    ((map_ne_zero_iff _ f.functionFieldMap.hom.injective).mpr a.ne_zero), sub_nonneg] at nn
  exact nn

end Surfaces.Eff.Parts
