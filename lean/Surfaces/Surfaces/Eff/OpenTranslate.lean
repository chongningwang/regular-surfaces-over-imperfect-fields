/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.OpenMultiply

/-! # Globalizing a family of translations

Compose the family with itself on the product of two copies of the
open parameter space. This agrees with the given group action on the
dense subscheme, so it descends to the entire group.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Family

variable {S : Scheme.{u}} {E U X C : Over S} [GrpObj E] {d : PointAction E C}
  {i : C ⟶ X} {j : U ⟶ E}

theorem Agrees.twice {f : U ⊗ X ⟶ X} (ag : Agrees d i j f) :
    ∃ a : (U ⊗ U) ⊗ X ⟶ X, Agrees d i (productMap j) a := by
  let p := fst (U ⊗ U) X
  let a := lift (p ≫ fst U U) (lift (p ≫ snd U U) (snd (U ⊗ U) X) ≫ f) ≫ f
  refine ⟨a, ?_⟩
  intro T t x
  simp only [a, p, productMap, ← Category.assoc, MonObj.comp_mul, comp_lift,
    lift_fst, lift_snd, ag _ _, d.mul]

theorem from_open {k : Type u} [Field k] {A B Y Z : Over (Spec (.of k))}
    [GrpObj A] [IsProper A.hom] [Smooth A.hom] [GeometricallyIrreducible A.hom]
    [IsIntegral Y.left] [IsIntegral Z.left] [IsSeparated Y.hom]
    {b : B ⟶ A} [IsOpenImmersion b.left] [Nonempty B.left]
    {l : Z ⟶ Y} [IsDominant l.left] {e : PointAction A Z}
    {f : B ⊗ Y ⟶ Y} (ag : Agrees e l b f) :
    ∃ a : A ⊗ Y ⟶ Y, Agrees e l (𝟙 A) a := by
  have : Smooth B.hom := by rw [← b.w]; infer_instance
  have := smooth_product B B
  have := isNoetherian_of_finiteType A.hom
  have : TopologicalSpace.NoetherianSpace B.left :=
    b.left.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact B.hom := inferInstance
  have : QuasiCompact (B ⊗ B).hom := by rw [Over.tensorObj_hom]; infer_instance
  have := isNoetherian_of_finiteType (B ⊗ B).hom
  have := smooth_productMap b
  have := surjective_productMap b
  obtain ⟨_, hf⟩ := ag.twice
  exact descend l e hf

end Family

end Surfaces.Eff
