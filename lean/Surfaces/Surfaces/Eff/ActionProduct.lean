/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PointAction
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-! # The product above an isogeny

If translation by an element of E moves the image in A by its image
under v, the pullback of X to E is E times the fiber over the identity.
The inverse sends a pair (t,x) to (t,t⁻¹ • x).
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {S : Scheme.{u}} {A E X T : Over S} [GrpObj A] [GrpObj E]
  {a : X ⟶ A} {v : E ⟶ A}

/-- The scheme-theoretic fiber over the identity. -/
noncomputable abbrev OriginFiber (a : X ⟶ A) : Over S :=
  Limits.pullback a η[A]

namespace OriginFiber

noncomputable abbrev incl (a : X ⟶ A) : OriginFiber a ⟶ X :=
  Limits.pullback.fst a η[A]

theorem image (a : X ⟶ A) : incl a ≫ a = 1 := by
  rw [incl, Limits.pullback.condition, Hom.one_def,
    toUnit_unique (Limits.pullback.snd a η[A]) (toUnit _)]

theorem ext {x y : T ⟶ OriginFiber a} (e : x ≫ incl a = y ≫ incl a) : x = y :=
  Limits.pullback.hom_ext e (toUnit_unique _ _)

noncomputable def point (x : T ⟶ X) (h : x ≫ a = 1) : T ⟶ OriginFiber a :=
  Limits.pullback.lift x (toUnit _) h

@[reassoc (attr := simp)]
theorem point_incl (x : T ⟶ X) (h : x ≫ a = 1) : point x h ≫ incl a = x :=
  Limits.pullback.lift_fst _ _ _

end OriginFiber

/-- Equivariance with translations through a homomorphism of group schemes.
The group notation on scheme-valued points in Mathlib is multiplicative. -/
structure Translation (a : X ⟶ A) (v : E ⟶ A) extends PointAction E X where
  image : ∀ {T : Over S} (t : T ⟶ E) (x : T ⟶ X),
    act t x ≫ a = (t ≫ v) * (x ≫ a)

namespace Translation

open OriginFiber

variable (d : Translation a v)

noncomputable def quotient : E ⊗ OriginFiber a ⟶ X :=
  d.act (fst _ _) (snd _ _ ≫ incl a)

theorem comp_quotient (y : T ⟶ E ⊗ OriginFiber a) :
    y ≫ d.quotient = d.act (y ≫ fst _ _) (y ≫ snd _ _ ≫ incl a) := by
  rw [quotient, d.natural]

theorem pair_quotient (t : T ⟶ E) (z : T ⟶ OriginFiber a) :
    lift t z ≫ d.quotient = d.act t (z ≫ incl a) := by
  rw [d.comp_quotient, lift_fst, lift_snd_assoc]

theorem square : d.quotient ≫ a = fst _ _ ≫ v := by
  rw [quotient, d.image, Category.assoc, OriginFiber.image, MonObj.comp_one, mul_one]

theorem cancel (t : T ⟶ E) {x y : T ⟶ X} (e : d.act t x = d.act t y) : x = y := by
  have eq := congrArg (d.act t⁻¹) e
  rwa [← d.mul, ← d.mul, inv_mul_cancel, d.one, d.one] at eq

theorem product [IsMonHom v] : IsPullback d.quotient (fst _ _) a v := by
  refine IsPullback.mk' d.square ?_ ?_
  · intro T x y eq fst_eq
    rw [d.comp_quotient, d.comp_quotient, fst_eq] at eq
    apply CartesianMonoidalCategory.hom_ext _ _ fst_eq
    apply OriginFiber.ext
    rw [Category.assoc, Category.assoc]
    exact d.cancel _ eq
  · intro T x t eq
    have z : d.act t⁻¹ x ≫ a = 1 := by
      rw [d.image, GrpObj.inv_comp, eq, inv_mul_cancel]
    refine ⟨lift t (point _ z), ?_, lift_fst _ _⟩
    rw [d.pair_quotient, point_incl, ← d.mul, mul_inv_cancel, d.one]

/-- Forgetting the structure map gives the actual Cartesian square of schemes. -/
theorem product_left [IsMonHom v] :
    IsPullback d.quotient.left (fst E (OriginFiber a)).left a.left v.left :=
  IsPullback.map (Over.forget S) d.product

end Translation

end Surfaces.Eff
