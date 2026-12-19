/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.OrbitQuotient
public import Surfaces.Eff.ActionBase

/-! # Diagonal actions and products with a torsor
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

variable {S : Scheme.{u}} {H A B C P T : Over S} [GrpObj H]
  {v : A ⟶ B} {d : PointAction H A} {c : PointAction H C}

namespace PointAction

@[expose] def trivial (H : Over S) [GrpObj H] (C : Over S) : PointAction H C where
  act _ z := z
  natural _ _ _ := rfl
  one _ := rfl
  mul _ _ _ := rfl

/-- Simultaneous action on both factors. -/
@[expose] def prod (d : PointAction H A) (c : PointAction H C) : PointAction H (A ⊗ C) where
  act s x := lift (d.act s (x ≫ fst _ _)) (c.act s (x ≫ snd _ _))
  natural f s x := by rw [comp_lift, d.natural, c.natural, Category.assoc, Category.assoc]
  one x := by rw [d.one, c.one]; exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  mul s t x := by rw [lift_fst, lift_snd, d.mul, c.mul]

@[reassoc] theorem prod_fst (s : T ⟶ H) (x : T ⟶ A ⊗ C) :
    (d.prod c).act s x ≫ fst A C = d.act s (x ≫ fst _ _) := lift_fst _ _

@[reassoc] theorem prod_snd (s : T ⟶ H) (x : T ⟶ A ⊗ C) :
    (d.prod c).act s x ≫ snd A C = c.act s (x ≫ snd _ _) := lift_snd _ _

theorem prod_lift (d : PointAction H A) (c : PointAction H C)
    (s : T ⟶ H) (x : T ⟶ A) (y : T ⟶ C) :
    (d.prod c).act s (lift x y) = lift (d.act s x) (c.act s y) := by
  change lift (d.act s (lift x y ≫ fst _ _)) (c.act s (lift x y ≫ snd _ _)) = _
  rw [lift_fst, lift_snd]

theorem prod_equivariant (d : PointAction H A) (π : C ⟶ P)
    (eq : ∀ {U : Over S} (s : U ⟶ H) (y : U ⟶ C), c.act s y ≫ π = y ≫ π) :
    Equivariant (d.prod c) (d.prod (trivial H P)) (A ◁ π) := by
  intro U s x
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerLeft_fst, prod_fst, prod_fst, Category.assoc, whiskerLeft_fst]
  · rw [Category.assoc, whiskerLeft_snd, prod_snd_assoc, prod_snd, eq, Category.assoc,
      Category.assoc, whiskerLeft_snd]
    rfl

end PointAction

theorem FiniteTorsor.prod_right (h : FiniteTorsor d v) (P : Over S) :
    FiniteTorsor (d.prod (PointAction.trivial H P)) (v ▷ P) := by
  have eq : Equivariant (d.prod (PointAction.trivial H P)) d (fst A P) :=
    fun {_} s x ↦ PointAction.prod_fst s x
  refine h.of_square eq (Family.right_square v P) ?_
  intro U s x
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, PointAction.prod_fst_assoc,
      h.invariant, Category.assoc, Category.assoc, whiskerRight_fst]
  · rw [Category.assoc, whiskerRight_snd, PointAction.prod_snd,
      Category.assoc, whiskerRight_snd]
    rfl

end

end Surfaces.Eff
