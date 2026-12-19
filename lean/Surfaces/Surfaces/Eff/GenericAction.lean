/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SpreadProduct

/-! # Extension of an action from the generic group element

It suffices to extend a single automorphism on the surface over the
function field of the group. We spread this morphism and descend the
action from the product of two copies of its open domain.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Family

variable {S : Scheme.{u}} {E U X C T : Over S} [GrpObj E]

theorem on_open [Smooth U.hom] [IsIntegral U.left] [IsIntegral T.left]
    [Flat C.hom] [IsReduced C.left] [IsSeparated X.hom] (d : PointAction E C)
    (i : C ⟶ X) (l : T ⟶ U) [IsDominant l.left] (j : U ⟶ E) (g : U ⊗ X ⟶ X)
    (ag : Agrees d i (l ≫ j) (l ▷ X ≫ g)) : Agrees d i j g := by
  have := dense_parameter l C
  have := reduced_product U C
  have h : U ◁ i ≫ g = d.act (fst U C ≫ j) (snd U C) ≫ i := by
    apply hom_ext (l ▷ C)
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, ← Category.assoc (l ▷ C),
      d.natural, whiskerRight_fst_assoc, whiskerRight_snd]
    have w : T ◁ i = lift (fst T C) (snd T C ≫ i) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [w]
    exact ag _ _
  intro W t x
  rw [← lift_whiskerLeft, Category.assoc, h, ← Category.assoc, d.natural,
    lift_fst_assoc, lift_snd]

variable {k : Type u} [Field k] {A B Y Z : Over (Spec (.of k))}
  [GrpObj A] [IsProper A.hom] [Smooth A.hom] [GeometricallyIrreducible A.hom]
  [IsIntegral A.left] [IsIntegral B.left] [IsIntegral Y.left] [IsIntegral Z.left]
  [IsProper Y.hom]

theorem from_generic (b : B ⟶ A) [Flat b.left] [IsPreimmersion b.left] [IsDominant b.left]
    (i : Z ⟶ Y) [IsDominant i.left] (d : PointAction A Z)
    {f : B ⊗ Y ⟶ Y} (ag : Agrees d i b f) :
    ∃ a : A ⊗ Y ⟶ Y, Agrees d i (𝟙 A) a := by
  obtain ⟨U, j, op, non, l, g, rfl, rfl⟩ := spread b f
  have : IsIntegral U.left := isIntegral_of_isOpenImmersion j.left
  have : Smooth U.hom := by rw [← j.w]; infer_instance
  have : IsDominant l.left := IsDominant.of_comp_of_isOpenImmersion l.left j.left
  exact from_open (on_open d i l j g ag)

theorem translate (b : B ⟶ A) [Flat b.left] [IsPreimmersion b.left] [IsDominant b.left]
    (i : Z ⟶ Y) [IsDominant i.left] {a : Y ⟶ A} {v : A ⟶ A}
    (d : Translation (i ≫ a) v) {f : B ⊗ Y ⟶ Y} (ag : Agrees d.toPointAction i b f) :
    Nonempty (Translation a v) := by
  obtain ⟨f, e⟩ := from_generic b i d.toPointAction ag
  exact ⟨translation i d e⟩

end Family

end Surfaces.Eff
