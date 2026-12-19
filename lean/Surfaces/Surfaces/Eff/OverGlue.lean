/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryExtension

/-! # Checking and gluing morphisms in the slice on an open cover
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

variable {S : Scheme.{u}} {T X Y : Over S}

/-- Test an equality locally on the source by factoring points through a chart. -/
theorem local_ext {I : Type*} {P : I → Over S} (j : ∀ i, P i ⟶ X)
    [∀ i, IsOpenImmersion (j i).left] (cover : ∀ x : X.left, ∃ i y, (j i).left y = x)
    (z : T ⟶ X) {f g : T ⟶ Y}
    (eq : ∀ {U : Over S} (p : U ⟶ T) (i : I) (x : U ⟶ P i),
      p ≫ z = x ≫ j i → p ≫ f = p ≫ g) : f = g := by
  let C : X.left.OpenCover := Scheme.Cover.mkOfCovers I (fun i ↦ (P i).left)
    (fun i ↦ (j i).left) cover
  apply Over.OverMorphism.ext
  apply Scheme.Cover.hom_ext (C.pullback₁ z.left)
  intro i
  let a := pullback.fst z.left (j i).left
  let b := pullback.snd z.left (j i).left
  let U := Over.mk (a ≫ T.hom)
  let p : U ⟶ T := Over.homMk a rfl
  let x : U ⟶ P i := Over.homMk b (by
    change b ≫ (P i).hom = a ≫ T.hom
    rw [← Over.w (j i), ← Category.assoc, pullback.condition.symm, Category.assoc, Over.w])
  exact congrArg Over.Hom.left (eq p i x (Over.OverMorphism.ext pullback.condition))

/-- Compatible morphisms on open subobjects glue over the base. -/
theorem over_glue {I : Type*} {P : I → Over S} (j : ∀ i, P i ⟶ X)
    [∀ i, IsOpenImmersion (j i).left] (cover : ∀ x : X.left, ∃ i y, (j i).left y = x)
    (f : ∀ i, P i ⟶ Y)
    (agree : ∀ {U : Over S} (i l : I) (a : U ⟶ P i) (b : U ⟶ P l),
      a ≫ j i = b ≫ j l → a ≫ f i = b ≫ f l) :
    ∃ g : X ⟶ Y, ∀ i, j i ≫ g = f i := by
  let C : X.left.OpenCover := Scheme.Cover.mkOfCovers I (fun i ↦ (P i).left)
    (fun i ↦ (j i).left) cover
  let F : ∀ i, C.X i ⟶ Y.left := fun i ↦ (f i).left
  have eq : ∀ i l, pullback.fst (C.f i) (C.f l) ≫ F i =
      pullback.snd (C.f i) (C.f l) ≫ F l := by
    intro i l
    let a := pullback.fst (j i).left (j l).left
    let b := pullback.snd (j i).left (j l).left
    let U := Over.mk (a ≫ (P i).hom)
    let p : U ⟶ P i := Over.homMk a rfl
    let q : U ⟶ P l := Over.homMk b (by
      change b ≫ (P l).hom = a ≫ (P i).hom
      rw [← Over.w (j l), ← Category.assoc, pullback.condition.symm, Category.assoc, Over.w])
    exact congrArg Over.Hom.left (agree i l p q (Over.OverMorphism.ext pullback.condition))
  have over : C.glueMorphisms F eq ≫ Y.hom = X.hom := by
    apply C.hom_ext
    intro i
    rw [← Category.assoc, C.ι_glueMorphisms F eq]
    exact (Over.w (f i)).trans (Over.w (j i)).symm
  exact ⟨Over.homMk _ over, fun i ↦ Over.OverMorphism.ext (C.ι_glueMorphisms F eq i)⟩

end Surfaces.Eff
