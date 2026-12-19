/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Resolution.LocalEquation
public import Surfaces.Red.Canonical.Model
public import TauCeti.AlgebraicGeometry.Birational.KrullDimension

/-! # Cartier representatives of pullback classes and exceptional divisors -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open WeilDivisor
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

namespace Surfaces.Red.Modification

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
  [IsNormalScheme X] [IsNormalScheme Y] (f : X ⟶ Y) [IsModification f]

/-- The pullback of a Cartier divisor is given by pulling back its local equations. -/
@[expose] def IsCartierPullback (Q : Scheme.CartierDivisor Y) (P : Scheme.CartierDivisor X) :
    Prop :=
  ∀ (x : X) (a : Y.functionFieldˣ), Q.IsLocalEquationAt (f x) a →
    P.IsLocalEquationAt x (Units.map f.functionFieldMap.hom a)

omit [IsNormalScheme X] [IsNormalScheme Y] [AlgebraicGeometry.IsNoetherian Y] in
theorem pullback_coeff {Q : Scheme.CartierDivisor Y} {P : Scheme.CartierDivisor X}
    (h : IsCartierPullback f Q P) (i : CodimensionOnePoint X)
    (a : Y.functionFieldˣ) (ha : Q.IsLocalEquationAt (f (i : X)) a) :
    P.toWeilDivisor i = X.ord (f.functionFieldMap.hom (a : Y.functionField)) (i : X) := by
  obtain ⟨V, hv, eq⟩ := isLocalEquationAt_iff.mp (h _ _ ha)
  have : Nonempty V := ⟨⟨_, hv⟩⟩
  exact coeff_toWeilDivisor_eq_ord P i hv (Units.map f.functionFieldMap.hom a) eq

omit [IsNormalScheme Y] [AlgebraicGeometry.IsNoetherian Y] in
theorem pullback_of_coeff (Q : Scheme.CartierDivisor Y) (P : Scheme.CartierDivisor X)
    (h : ∀ (i : CodimensionOnePoint X) (a : Y.functionFieldˣ), Q.IsLocalEquationAt (f (i : X)) a →
      P.toWeilDivisor i = X.ord (f.functionFieldMap.hom (a : Y.functionField)) (i : X)) :
    IsCartierPullback f Q P := by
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

/-- Construct the total transform, with its line bundle, and prove uniqueness
from the orders of the local equations on the normal source. -/
theorem cartier_pullback (Q : Scheme.CartierDivisor Y) :
    ∃ P : Scheme.CartierDivisor X, IsCartierPullback f Q P ∧
      P.toLineBundleClass = LineBundleClass.pullback f Q.toLineBundleClass ∧
      ∀ P', IsCartierPullback f Q P' → P' = P := by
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
  obtain ⟨c, hc⟩ := total_orders f Q (isLocallyPrincipal_toWeilDivisor R) e
  let P := R + Scheme.principalCartierDivisor X c
  suffices h : IsCartierPullback f Q P by
    refine ⟨P, h, ?_, fun P' h' ↦ ?_⟩
    · unfold P
      rw [toLineBundleClass_add, toLineBundleClass_principalCartierDivisor, mul_one, hr]
    apply toWeilDivisor_injective
    ext i
    obtain ⟨b, hb⟩ := exists_isLocalEquationAt Q (f (i : X))
    exact (pullback_coeff f h' i b hb).trans (pullback_coeff f h i b hb).symm
  apply pullback_of_coeff
  intro i b hb
  unfold P
  erw [← toWeilDivisorHom_apply, map_add, toWeilDivisorHom_apply, toWeilDivisorHom_apply,
    toWeilDivisor_principalCartierDivisor (Additive.ofMul c)]
  change coeff (R.toWeilDivisor + _) i = _
  rw [coeff_add, OrderSystem.coeff_principalDivisor, OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_apply]
  exact hc i b hb

omit [IsNormalScheme X] in
/-- The pulled-back Cartier divisor keeps the coefficient at a strict prime. -/
theorem strict_coefficient {Q : Scheme.CartierDivisor Y} {P : Scheme.CartierDivisor X}
    (hp : IsCartierPullback f Q P) (j : CodimensionOnePoint Y) :
    P.toWeilDivisor (strictPrime f j) = Q.toWeilDivisor j := by
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ j.property
  obtain ⟨U, hu, iso⟩ := iso_near f (j : Y)
  obtain ⟨a, ha⟩ := exists_isLocalEquationAt Q (j : Y)
  have im := strictPrime_image f j
  rw [pullback_coeff f hp _ a (by rw [im]; exact ha),
    ord_over_iso f U (im.symm ▸ hu : f (strictPrime f j : X) ∈ U), im]
  obtain ⟨V, hv, eq⟩ := isLocalEquationAt_iff.mp ha
  have : Nonempty V := ⟨⟨_, hv⟩⟩
  exact (coeff_toWeilDivisor_eq_ord Q j hv a eq).symm

/-- A Cartier representative of the pullback class with exactly the prescribed
coefficients on all strict transforms. -/
theorem cartier_representative (Q : Scheme.CartierDivisor Y) :
    ∃ P : Scheme.CartierDivisor X,
      P.toLineBundleClass = LineBundleClass.pullback f Q.toLineBundleClass ∧
      ∀ j, P.toWeilDivisor (strictPrime f j) = Q.toWeilDivisor j := by
  obtain ⟨P, hp, line, _⟩ := cartier_pullback f Q
  refine ⟨P, line, fun j ↦ ?_⟩
  exact strict_coefficient f hp j

omit [IsNormalScheme Y] in
/-- The moving member can be changed by linear equivalence before pulling back. -/
theorem move_cartier (Q : Scheme.CartierDivisor Y) {M N : SchemeWeilDivisor Y}
    (mem : N ∈ (Canonical.orders Y).completeLinearSystem M) (n : ℕ) :
    ∃ P : Scheme.CartierDivisor Y, P.toWeilDivisor = Q.toWeilDivisor + n • (N - M) ∧
      P.toLineBundleClass = Q.toLineBundleClass := by
  obtain ⟨g, hg⟩ := (Canonical.orders Y).linearlyEquivalent_iff_exists_principalDivisor.mp
    ((Canonical.orders Y).mem_completeLinearSystem.mp mem).2.symm
  let u := n • g
  refine ⟨Q + Scheme.principalCartierDivisor Y u.toMul, ?_, ?_⟩
  · rw [← toWeilDivisorHom_apply, map_add, toWeilDivisorHom_apply, toWeilDivisorHom_apply,
      toWeilDivisor_principalCartierDivisor u]
    change _ + (Canonical.orders Y).principalDivisor (n • g) = _
    rw [← OrderSystem.principalHom_apply, map_nsmul, OrderSystem.principalHom_apply, hg]
  rw [toLineBundleClass_add, toLineBundleClass_principalCartierDivisor, mul_one]

omit [IsNormalScheme X] [AlgebraicGeometry.IsNoetherian X] in
/-- Over a surface every prime outside the strict transforms maps to a closed point. -/
theorem closed_of_not_strict {k : Type u} [Field k] (q : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType q] (dim : topologicalKrullDim X = 2) (i : CodimensionOnePoint X)
    (out : i ∉ Set.range (strictPrime f)) : IsClosed {f (i : X)} := by
  let _ : Y.Over (Spec (.of k)) := ⟨q⟩
  have : LocallyOfFiniteType (Y ↘ Spec (.of k)) := ‹LocallyOfFiniteType q›
  have dimY := ((IsModification.birational f).topologicalKrullDim_eq_of_locallyOfFiniteType
    (f ≫ q) q).symm.trans dim
  have ng : f (i : X) ≠ genericPoint Y := by
    intro eq
    obtain ⟨U, dense, _, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := f)
    have : Nonempty U := dense.nonempty.to_subtype
    have mem : f (i : X) ∈ U := eq.symm ▸ Scheme.genericPoint_mem U
    let x : (f ⁻¹ᵁ U).toScheme := ⟨i, mem⟩
    have : IsOpenImmersion ((f ⁻¹ᵁ U).ι ≫ f) := by
      rw [← morphismRestrict_ι]
      infer_instance
    have hi : Order.coheight ((f ⁻¹ᵁ U).ι x) = 1 := i.property
    rw [coheight_eq_of_isOpenImmersion] at hi
    have ht : Order.coheight (f (i : X)) = 1 := by
      change Order.coheight (((f ⁻¹ᵁ U).ι ≫ f) x) = 1
      rw [coheight_eq_of_isOpenImmersion]
      exact hi
    rw [eq, Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint] at ht
    contradiction
  by_contra nc
  let j : CodimensionOnePoint Y := ⟨_, prime_of_dimension_two k dimY ng nc⟩
  exact out ⟨j, ((unique_prime f j).unique (strictPrime_image f j) (show f (i : X) = _ from rfl))⟩

/-- The difference from the strict transform is supported on the exceptional locus. -/
theorem exceptional_part {l : Type u} [Field l] [X.Over (Spec (.of l))]
    (h : RegularSurface l X) (Q : Scheme.CartierDivisor Y) :
    ∃ E : SchemeWeilDivisor X, (∀ j, E (strictPrime f j) = 0) ∧
      h.line (strict f Q.toWeilDivisor + E) = LineBundleClass.pullback f Q.toLineBundleClass := by
  obtain ⟨P, rep, coeff⟩ := cartier_representative f Q
  refine ⟨P.toWeilDivisor - strict f Q.toWeilDivisor, fun j ↦ ?_, ?_⟩
  · rw [Finsupp.sub_apply, strict_coeff, coeff, sub_self]
  rw [add_sub_cancel]
  have := h.factorial
  apply Additive.ofMul.injective
  rw [← h.line_compat, weilToLineBundleClassHom_toWeilDivisor, rep]

end Surfaces.Red.Modification
