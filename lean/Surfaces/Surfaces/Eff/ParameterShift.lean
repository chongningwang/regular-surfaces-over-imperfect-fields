/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.GenericAction

/-! # Translation by one parameter

The automorphism over T acts on the first coordinate of C × T. Extending
it across a dense subscheme of the surface gives the family needed for descent.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace PointAction

variable {S : Scheme.{u}} {G C T X : Over S} [GrpObj G]

noncomputable def shift (d : PointAction G C) (b : T ⟶ G) : C ⊗ T ⟶ C ⊗ T :=
  lift (d.act (snd _ _ ≫ b) (fst _ _)) (snd _ _)

theorem apply_shift (d : PointAction G C) (b : T ⟶ G) {W : Over S}
    (y : W ⟶ C ⊗ T) :
    y ≫ d.shift b = lift (d.act (y ≫ snd _ _ ≫ b) (y ≫ fst _ _)) (y ≫ snd _ _) := by
  rw [shift, comp_lift, d.natural]

theorem shift_mul (d : PointAction G C) (b a : T ⟶ G) :
    d.shift b ≫ d.shift a = d.shift (a * b) := by
  rw [d.apply_shift, shift, lift_snd_assoc, lift_fst, lift_snd, ← d.mul, shift,
    MonObj.comp_mul]

theorem shift_one (d : PointAction G C) (T : Over S) :
    d.shift (1 : T ⟶ G) = 𝟙 _ := by
  rw [shift, MonObj.comp_one, d.one, lift_fst_snd]

noncomputable def shiftIso (d : PointAction G C) (b : T ⟶ G) : C ⊗ T ≅ C ⊗ T where
  hom := d.shift b
  inv := d.shift b⁻¹
  hom_inv_id := by rw [d.shift_mul, inv_mul_cancel, d.shift_one]
  inv_hom_id := by rw [d.shift_mul, mul_inv_cancel, d.shift_one]

theorem shift_over (d : PointAction G C) (b : T ⟶ G) :
    (d.shiftIso b).hom ≫ snd _ _ = snd _ _ := lift_snd _ _

theorem agrees_of_extension (d : PointAction G C) (b : T ⟶ G) (i : C ⟶ X)
    {u : X ⊗ T ⟶ X ⊗ T} (w : i ▷ T ≫ u = (d.shiftIso b).hom ≫ i ▷ T) :
    Family.Agrees d i b (lift (snd T X) (fst T X) ≫ u ≫ fst _ _) := by
  intro W t x
  rw [← Category.assoc, comp_lift, lift_snd, lift_fst, ← lift_whiskerRight,
    Category.assoc, ← Category.assoc (i ▷ T), w, Category.assoc,
    whiskerRight_fst, ← Category.assoc]
  change lift x t ≫ d.shift b ≫ fst C T ≫ i = _
  rw [← Category.assoc, d.apply_shift, lift_snd_assoc, lift_fst, lift_fst_assoc]

end PointAction

end Surfaces.Eff
