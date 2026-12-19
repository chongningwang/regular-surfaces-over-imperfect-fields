/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ActionOrbit

/-! # Transport above a torsor along an equivariant map
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {S : Scheme.{u}} {H A B Y Z T : Over S} [GrpObj H] {U V : Scheme.{u}}

variable {c : PointAction H Y} {d : PointAction H A} {π : Y ⟶ A} {v : A ⟶ B}

/-- Equivariance is tested on arbitrary schemes over the base. -/
@[expose] def Equivariant (c : PointAction H Y) (d : PointAction H A) (π : Y ⟶ A) : Prop :=
  ∀ {W : Over S} (s : W ⟶ H) (y : W ⟶ Y), c.act s y ≫ π = d.act s (y ≫ π)

namespace FiniteTorsor

variable (h : FiniteTorsor d v) (e : Equivariant c d π)

include h e

/-- The action relation gives the unique transport between two fibers
above points with the same image in B. -/
theorem transport (a : U ⟶ A.left) (z : U ⟶ Y.left)
    (eq : a ≫ v.left = z ≫ π.left ≫ v.left) :
    ∃! y : U ⟶ Y.left, c.Orbit z y ∧ y ≫ π.left = a := by
  let W := Over.mk (z ≫ Y.hom)
  let x : W ⟶ Y := Over.homMk z rfl
  let b : W ⟶ A := Over.homMk a (by
    change a ≫ A.hom = z ≫ Y.hom
    rw [← Over.w v, ← Category.assoc, eq, Category.assoc, Category.assoc, Over.w, Over.w])
  have u : (x ≫ π) ≫ v = b ≫ v := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left, Over.comp_left, Category.assoc]
    exact eq.symm
  obtain ⟨s, hs, uniq⟩ := h.relation _ _ u
  refine ⟨(c.act s x).left, ⟨c.orbit s x, ?_⟩, ?_⟩
  · exact congrArg Over.Hom.left ((e s x).trans hs)
  rintro y ⟨g, f⟩
  obtain ⟨t, rfl⟩ := (c.orbit_iff x _).mp g
  have w : d.act t (x ≫ π) = b := (e t x).symm.trans (Over.OverMorphism.ext f)
  rw [uniq t w]

theorem orbit_image (s : T ⟶ H) (z : T ⟶ Y) :
    (c.act s z ≫ π) ≫ v = (z ≫ π) ≫ v := by rw [e, h.invariant]

theorem action_free (s t : T ⟶ H) (x : T ⟶ Y) (a : c.act s x = c.act t x) : s = t := by
  have eq : d.act s (x ≫ π) = d.act t (x ≫ π) := by rw [← e, ← e, a]
  exact (h.relation (x ≫ π) _ (h.invariant _ _).symm).unique eq rfl

end FiniteTorsor

end Surfaces.Eff
