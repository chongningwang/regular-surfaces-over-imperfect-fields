/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveWitness
public import TauCeti.AlgebraicGeometry.Birational.AlgHom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Lift
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.GroupLaw
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth
public import TauCeti.FieldTheory.FunctionField.Elliptic.Nonsingular

/-! # The genus-one Abel map without a rational point

Over the algebraic closure, Weierstrass coordinates identify the function field
with that of an elliptic curve. The isomorphism extends across both proper smooth
curves. This supplies the geometric group in `ParaAbelian`, so the identity of
the original curve serves as the nonconstant map over the ground field.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {B : Scheme.{u}} [B.Over (Spec (.of k))] [B.IsCurveOver k]

attribute [local instance high] Scheme.functionFieldBaseAlgebra

/-- Identify a smooth genus-one curve over an algebraically closed field with
a projective Weierstrass model, respecting the structure maps. -/
theorem genus_one_weierstrass [IsAlgClosed k] (gen : Scheme.genus k B = 1)
    (sm : Smooth (B ↘ Spec (.of k))) :
    ∃ (W : WeierstrassCurve k) (_ : W.IsElliptic) (i : W.projModel ≅ B),
      i.hom ≫ B ↘ Spec (.of k) = W.projModelOver := by
  have := Scheme.IsCurveOver.isNoetherian k B
  have := Scheme.IsSeparated.of_isSeparated (B ↘ Spec (.of k))
  have (t : CodimensionOnePoint B) : IsDiscreteValuationRing (B.presheaf.stalk (t : B)) :=
    isDiscreteValuationRing_stalk_of_smooth k t
  have ex := Scheme.IsCurveOver.valuativeCriterion_existence k B
  have low := Scheme.IsCurveOver.coheight_le_one (X := B) (k := k)
  have hF := Scheme.IsCurveOver.isFunctionField (X := B) (k := k)
  have closed : IsIntegrallyClosedIn k B.functionField :=
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  have hg := (SchemeWeilDivisor.genus_eq_genus_functionField ex low hF closed).symm.trans gen
  have he := TauCeti.isEllipticFunctionField_of_genus_eq_one hF hg
  obtain ⟨P, W, x, y, hp, hw, h⟩ :=
    he.exists_isWeierstrassCoordinates_isElliptic hF closed
  let e := W.projModelFunctionFieldBaseAlgEquiv.trans
    (WeierstrassCurve.Affine.functionFieldEquivOfAdjoinEqTop h.equation h.transcendental_x
      (h.adjoin_eq_top hF hp))
  let i := Scheme.isoOfFunctionFieldAlgEquiv
    (Scheme.IsCurveOver.valuationRing_stalk k W.projModel)
    (Scheme.IsCurveOver.valuationRing_stalk k B) e.symm
  exact ⟨W, hw, i, HomIsOver.comp_over⟩

/-- The geometric group law suffices even when the curve has no rational point. -/
theorem genus_one_para (c : Function.Bijective (baseRingToGlobalSections k B))
    (gen : Scheme.genus k B = 1) (sm : Smooth (B ↘ Spec (.of k))) :
    ParaAbelian k (B ↘ Spec (.of k)) := by
  let K := AlgebraicClosure k
  have := Scheme.IsCurveOver.isNoetherian k B
  have : TauCeti.AlgebraicGeometry.IsRegular B :=
    ⟨isRegularLocalRing_stalk_of_smooth (B ↘ Spec (.of k))⟩
  have := extend_irreducible K c
  let C := Extend k K B
  let _ := Extend.over k K B
  have smooth : Smooth (C ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (Extend.square k K B) sm
  have := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of K))
  have : TauCeti.AlgebraicGeometry.IsRegular C :=
    ⟨isRegularLocalRing_stalk_of_smooth (C ↘ Spec (.of K))⟩
  have : IsIntegral C := isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨curve, g, -⟩ := curve_change c K
  obtain ⟨W, hw, i, over⟩ := genus_one_weierstrass (g.trans gen) smooth
  refine ⟨inferInstance, Over.mk W.projModelOver, inferInstance, i.hom ≫ Extend.fst k K B,
    inferInstanceAs (IsProper W.projModelOver),
    inferInstanceAs (GeometricallyIntegral W.projModelOver), ?_⟩
  have sq : IsPullback i.hom W.projModelOver (Extend.base k K B) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact over⟩
  have t := sq.paste_horiz (Extend.square k K B)
  rw [Category.id_comp] at t
  exact t

/-- The genus-one case of the unpointed Abel map. -/
theorem genus_one_abel (c : Function.Bijective (baseRingToGlobalSections k B))
    (gen : Scheme.genus k B = 1) (sm : Smooth (B ↘ Spec (.of k))) :
    ∃ (P : Scheme.{u}) (π : P ⟶ Spec (.of k)) (a : B ⟶ P),
      ParaAbelian k π ∧ a ≫ π = B ↘ Spec (.of k) ∧ ¬ (Set.range a).Subsingleton := by
  refine ⟨B, _, 𝟙 B, genus_one_para c gen sm, Category.id_comp _, fun sub ↦ ?_⟩
  have ss : Subsingleton B := ⟨fun x y ↦ sub (Set.mem_range_self x) (Set.mem_range_self y)⟩
  have zero := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr ss
  rw [Scheme.IsCurveOver.topologicalKrullDim_eq_one k] at zero
  contradiction

end Surfaces.Eff
