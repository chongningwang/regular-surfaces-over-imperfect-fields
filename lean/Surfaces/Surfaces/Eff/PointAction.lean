/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Statements
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-! # Actions specified on all scheme-valued points

The naturality requirement includes arbitrary nonreduced test schemes.
Evaluation on the product recovers the action morphism and its two laws.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory MonObj

variable {S : Scheme.{u}} {G X T : Over S} [MonObj G]

/-- A left action in the functor-of-points description. -/
structure PointAction (G : Over S) [MonObj G] (X : Over S) where
  act : ∀ {T : Over S}, (T ⟶ G) → (T ⟶ X) → (T ⟶ X)
  natural : ∀ {T U : Over S} (f : U ⟶ T) (g : T ⟶ G) (x : T ⟶ X),
    f ≫ act g x = act (f ≫ g) (f ≫ x)
  one : ∀ {T : Over S} (x : T ⟶ X), act 1 x = x
  mul : ∀ {T : Over S} (g h : T ⟶ G) (x : T ⟶ X), act (g * h) x = act g (act h x)

namespace PointAction

variable (d : PointAction G X)

/-- The action morphism defined by the universal pair. -/
@[instance_reducible] noncomputable def obj : ModObj G X where
  smul := d.act (fst G X) (snd G X)
  one_smul := by
    change η[G] ▷ X ≫ d.act _ _ = (λ_ X).hom
    rw [d.natural, whiskerRight_fst, whiskerRight_snd, leftUnitor_hom,
      toUnit_unique (fst _ _) (toUnit _), ← Hom.one_def, d.one]
  mul_smul := by
    change μ[G] ▷ X ≫ d.act _ _ =
      (α_ G G X).hom ≫ G ◁ d.act (fst G X) (snd G X) ≫ d.act _ _
    rw [d.natural, whiskerRight_fst, whiskerRight_snd, ← Category.assoc, d.natural]
    simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd, associator_hom_fst]
    rw [← Category.assoc, d.natural, Category.assoc, associator_hom_snd_fst, Category.assoc,
      associator_hom_snd_snd, ← d.mul, Hom.mul_def, lift_comp_fst_snd]

theorem smul (g : T ⟶ G) (x : T ⟶ X) :
    let _ := d.obj
    g • x = d.act g x := by
  let _ := d.obj
  change lift g x ≫ d.act _ _ = _
  rw [d.natural, lift_fst, lift_snd]

end PointAction

end Surfaces.Eff
