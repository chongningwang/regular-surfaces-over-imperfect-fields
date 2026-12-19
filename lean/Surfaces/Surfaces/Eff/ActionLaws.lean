/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ActionBase
public import Surfaces.Eff.ActionProduct

/-! # Extending identities of morphisms from a dense subscheme

A dense equivariant map from a scheme with an action determines the
action laws for any extension of the action morphism.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {S : Scheme.{u}} {G E C X Y T A : Over S} [GrpObj G] [GrpObj E]

namespace Family

/-- Agreement as morphisms, tested on all schemes over the base. -/
@[expose] def Agrees (d : PointAction E C) (i : C ⟶ X) (j : A ⟶ E) (f : A ⊗ X ⟶ X) : Prop :=
  ∀ {T : Over S} (t : T ⟶ A) (x : T ⟶ C),
    lift t (x ≫ i) ≫ f = d.act (t ≫ j) x ≫ i

variable [IsIntegral X.left] [IsIntegral C.left]

theorem ext_points [Smooth A.hom] [IsSeparated Y.hom] {f g : A ⊗ X ⟶ Y}
    (i : C ⟶ X) [IsDominant i.left]
    (e : ∀ {T : Over S} (t : T ⟶ A) (x : T ⟶ C),
      lift t (x ≫ i) ≫ f = lift t (x ≫ i) ≫ g) : f = g := by
  apply Family.ext i
  have w : A ◁ i = lift (fst A C) (snd A C ≫ i) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [w]
  exact e _ _

omit [IsIntegral C.left] in
theorem one [IsSeparated X.hom] (i : C ⟶ X) [IsDominant i.left] (d : PointAction E C)
    {f : E ⊗ X ⟶ X} (ag : Agrees d i (𝟙 E) f) (x : T ⟶ X) :
    lift 1 x ≫ f = x := by
  have h : lift 1 (𝟙 X) ≫ f = 𝟙 X := by
    apply hom_ext i
    rw [← Category.assoc, comp_lift, MonObj.comp_one, Category.comp_id]
    simpa only [Category.comp_id, Category.id_comp, d.one] using ag (1 : C ⟶ E) (𝟙 C)
  simpa only [← Category.assoc, comp_lift, MonObj.comp_one, Category.comp_id] using
    congrArg (x ≫ ·) h

theorem mul [IsSeparated X.hom] [Smooth E.hom] (i : C ⟶ X) [IsDominant i.left]
    (d : PointAction E C) {f : E ⊗ X ⟶ X} (ag : Agrees d i (𝟙 E) f)
    (s t : T ⟶ E) (x : T ⟶ X) :
    lift (s * t) x ≫ f = lift s (lift t x ≫ f) ≫ f := by
  let A := E ⊗ E
  have : Smooth A.hom := smooth_product E E
  let a := fst A X ≫ fst E E
  let b := fst A X ≫ snd E E
  let y := snd A X
  have h : lift (a * b) y ≫ f = lift a (lift b y ≫ f) ≫ f := by
    apply ext_points i
    intro W w c
    simp only [a, b, y, ← Category.assoc, comp_lift, MonObj.comp_mul,
      lift_fst, lift_snd, ag _ _, Category.comp_id, d.mul]
  have m := congrArg (lift (lift s t) x ≫ ·) h
  simpa only [a, b, y, A, ← Category.assoc, comp_lift, MonObj.comp_mul, lift_fst, lift_snd] using m

theorem image [Smooth E.hom] [IsSeparated G.hom]
    (i : C ⟶ X) [IsDominant i.left] {a : X ⟶ G} {v : E ⟶ G}
    (d : Translation (i ≫ a) v) {f : E ⊗ X ⟶ X}
    (ag : Agrees d.toPointAction i (𝟙 E) f) (s : T ⟶ E) (x : T ⟶ X) :
    (lift s x ≫ f) ≫ a = (s ≫ v) * (x ≫ a) := by
  have h : f ≫ a = (fst E X ≫ v) * (snd E X ≫ a) := by
    apply ext_points i
    intro W t c
    rw [← Category.assoc, ag, Category.comp_id, Category.assoc, d.image,
      MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc, Category.assoc]
  rw [Category.assoc, h, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc]

/-- A family extending the action on a dense subscheme is a group action
and it preserves the translation formula. -/
noncomputable def translation [Smooth E.hom] [IsSeparated X.hom] [IsSeparated G.hom]
    (i : C ⟶ X) [IsDominant i.left] {a : X ⟶ G} {v : E ⟶ G}
    (d : Translation (i ≫ a) v) {f : E ⊗ X ⟶ X}
    (ag : Agrees d.toPointAction i (𝟙 E) f) : Translation a v where
  act s x := lift s x ≫ f
  natural g s x := by rw [← Category.assoc, comp_lift]
  one := one i _ ag
  mul := mul i _ ag
  image := image i d ag

end Family

end Surfaces.Eff
