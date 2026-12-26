/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DiagonalMap

public import TauCeti.AlgebraicGeometry.Morphisms.Flat.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # A reduced source dominating the diagonal quotient

A schematically dense orbit on C suffices. In the quotient, the action
on the orbit can be transferred to the smooth factor by the inverse action.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj


variable {S : Scheme.{u}} {H A C P T U Z : Over S} [GrpObj H]
  {d : PointAction H A} {c : PointAction H C} {q : A ⊗ C ⟶ Z}

private theorem orbit_square (A : Over S) (a : T ⟶ P) (y : T ⟶ C) :
    IsPullback (lift (snd A T ≫ a) (A ◁ y)).left (snd A T).left
      (P ◁ snd A C).left (lift a y).left := by
  apply IsPullback.of_right _ _ (Family.left_square P (snd A C)).flip
  · rw [← Over.comp_left, lift_snd, ← Over.comp_left, lift_snd]
    exact Family.left_square A y
  · rw [← Over.comp_left, ← Over.comp_left]
    apply congrArg Over.Hom.left
    apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem transfer (g : FiniteTorsor (d.prod c) q) (π : U ⟶ P) (t : T ⟶ U)
    (s : T ⟶ H) (x : U ⟶ C) :
    lift (snd A T ≫ t ≫ π) (A ◁ c.act s (t ≫ x)) ≫ P ◁ q =
      lift (d.act (snd A T ≫ s)⁻¹ (fst A T)) (snd A T ≫ t) ≫
        lift (snd A U ≫ π) ((A ◁ x) ≫ q) := by
  have e (f : T ⟶ C) : A ◁ f = lift (fst A T) (snd A T ≫ f) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · have w := g.invariant (snd A T ≫ s)
      (lift (d.act (snd A T ≫ s)⁻¹ (fst A T)) (snd A T ≫ t ≫ x))
    rw [PointAction.prod_lift, ← d.mul, mul_inv_cancel, d.one] at w
    rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, e, c.natural, w,
      Category.assoc, lift_snd, ← Category.assoc _ (A ◁ x) q]
    apply congrArg (· ≫ q)
    apply CartesianMonoidalCategory.hom_ext <;> simp

theorem FiniteTorsor.reduced_of_dense_orbit (g : FiniteTorsor (d.prod c) q)
    (π : U ⟶ P) (t : T ⟶ U) (s : T ⟶ H) (x : U ⟶ C)
    [Smooth A.hom] [IsReduced U.left] [CompactSpace (A ⊗ U).left]
    [QuasiSeparatedSpace (P ⊗ Z).left] [CompactSpace T.left]
    [QuasiSeparatedSpace (P ⊗ C).left]
    (dense : IsSchemeTheoreticallyDominant (lift (t ≫ π) (c.act s (t ≫ x))).left) :
    IsReduced (P ⊗ Z).left := by
  have : Flat (snd A C).left := by rw [Over.snd_left]; infer_instance
  have : Flat (P ◁ snd A C).left :=
    MorphismProperty.of_isPullback (Family.left_square P (snd A C)).flip inferInstance
  have := IsSchemeTheoreticallyDominant.of_isPullback
    (orbit_square A (t ≫ π) (c.act s (t ≫ x))).flip
  have := (g.prod_left P).flat
  have := (g.prod_left P).surjective
  let f := lift (snd A U ≫ π) ((A ◁ x) ≫ q)
  let j := lift (d.act (snd A T ≫ s)⁻¹ (fst A T)) (snd A T ≫ t)
  have : IsSchemeTheoreticallyDominant (j.left ≫ f.left) := by
    unfold j f
    rw [← Over.comp_left, ← transfer g, Over.comp_left]
    infer_instance
  have := IsSchemeTheoreticallyDominant.of_comp j.left f.left
  have := Family.reduced_product A U
  exact IsSchemeTheoreticallyDominant.isReduced f.left

end Surfaces.Eff
