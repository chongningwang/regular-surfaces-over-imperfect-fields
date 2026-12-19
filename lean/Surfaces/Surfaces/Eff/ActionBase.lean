/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PointAction
public import TauCeti.AlgebraicGeometry.Pullback.Carrier
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-! # Families of morphisms parametrized by smooth schemes

A dense morphism onto an integral target remains dense after a flat
base change. Thus a family with smooth parameter space is determined
by its restriction to a dense subscheme of the source.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {S : Scheme.{u}} {A B T X Y C : Over S}

theorem flat_dense {Z W V U : Scheme.{u}} {i : W ⟶ Z} {j : U ⟶ V}
    {p : U ⟶ W} {q : V ⟶ Z} (s : IsPullback j p q i)
    [IsIntegral Z] [Flat q] (dense : genericPoint Z ∈ Set.range i) : IsDominant j := by
  rw [isDominant_iff, DenseRange, Scheme.Pullback.range_fst_of_isPullback s]
  intro x
  obtain ⟨y, sp, eq⟩ := Flat.generalizingMap q (genericPoint_specializes (q x))
  exact closure_mono (Set.singleton_subset_iff.mpr
    (show y ∈ q ⁻¹' Set.range i from
      show q y ∈ Set.range i from eq.symm ▸ dense)) (specializes_iff_mem_closure.mp sp)

namespace Family

theorem left_square (A : Over S) (i : C ⟶ X) :
    IsPullback (A ◁ i).left (snd A C).left (snd A X).left i.left := by
  apply IsPullback.of_right _ _ (IsPullback.of_hasPullback A.hom X.hom)
  · rw [Over.snd_left, Over.whiskerLeft_left_fst, Over.w]
    exact IsPullback.of_hasPullback _ _
  · exact congrArg Over.Hom.left (whiskerLeft_snd A i)

theorem right_square (i : A ⟶ B) (C : Over S) :
    IsPullback (i ▷ C).left (fst A C).left (fst B C).left i.left := by
  apply IsPullback.of_right _ _ (IsPullback.of_hasPullback B.hom C.hom).flip
  · rw [Over.fst_left, Over.whiskerRight_left_snd, Over.w]
    exact (IsPullback.of_hasPullback _ _).flip
  · exact congrArg Over.Hom.left (whiskerRight_fst i C)

theorem smooth_product (A B : Over S) [Smooth A.hom] [Smooth B.hom] :
    Smooth (A ⊗ B).hom := by
  rw [Over.tensorObj_hom]
  infer_instance

theorem reduced_product (A X : Over S) [Smooth A.hom] [IsReduced X.left] :
    IsReduced (A ⊗ X).left := by
  have : Smooth (snd A X).left := by rw [Over.snd_left]; infer_instance
  exact (snd A X).left.isReduced_of_smooth

theorem dense (A : Over S) (i : C ⟶ X) [Flat A.hom]
    [IsIntegral X.left] [IsIntegral C.left] [IsDominant i.left] :
    IsDominant (A ◁ i).left := by
  have : Flat (snd A X).left := by rw [Over.snd_left]; infer_instance
  exact flat_dense (left_square A i) ⟨_, i.left.genericPoint_eq_of_isDominant⟩

theorem dense_parameter (i : A ⟶ B) (X : Over S) [Flat X.hom]
    [IsIntegral B.left] [IsIntegral A.left] [IsDominant i.left] :
    IsDominant (i ▷ X).left := by
  have : Flat (fst B X).left := by rw [Over.fst_left]; infer_instance
  exact flat_dense (right_square i X) ⟨_, i.left.genericPoint_eq_of_isDominant⟩

theorem hom_ext [IsReduced A.left] [IsSeparated Y.hom]
    {f g : A ⟶ Y} (i : B ⟶ A) [IsDominant i.left] (e : i ≫ f = i ≫ g) : f = g :=
  Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated Y.hom
    (f.w.trans g.w.symm) i.left (congrArg Over.Hom.left e))

theorem ext [Smooth A.hom] [IsIntegral X.left] [IsIntegral C.left] [IsSeparated Y.hom]
    {f g : A ⊗ X ⟶ Y} (i : C ⟶ X) [IsDominant i.left]
    (e : A ◁ i ≫ f = A ◁ i ≫ g) : f = g := by
  have := reduced_product A X
  have := dense A i
  exact hom_ext _ e

end Family

end Surfaces.Eff
