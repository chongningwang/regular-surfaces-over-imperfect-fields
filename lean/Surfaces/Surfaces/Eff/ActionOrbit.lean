/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteTorsor

/-! # Orbits on scheme-valued points in descent
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {S : Scheme.{u}} {H A B Y Z T : Over S} [GrpObj H] {U V : Scheme.{u}}

namespace PointAction

variable (c : PointAction H Y)

/-- A pair of points in the action relation, with the base map implicit.
The source need not come equipped with an S-scheme structure. -/
@[expose] def Orbit (x y : U ⟶ Y.left) : Prop :=
  ∃ t : U ⟶ (H ⊗ Y).left, t ≫ (snd H Y).left = x ∧
    t ≫ (c.act (fst H Y) (snd H Y)).left = y

theorem orbit_iff (x : T ⟶ Y) (y : T.left ⟶ Y.left) :
    c.Orbit x.left y ↔ ∃ s : T ⟶ H, (c.act s x).left = y := by
  constructor
  · rintro ⟨t, hx, hy⟩
    let z : T ⟶ H ⊗ Y := Over.homMk t (by
      rw [← Over.w (snd H Y), ← Category.assoc, hx, Over.w])
    have e : z ≫ snd H Y = x := Over.OverMorphism.ext hx
    refine ⟨z ≫ fst H Y, ?_⟩
    rw [← e, ← c.natural]
    exact hy
  · rintro ⟨s, rfl⟩
    refine ⟨(lift s x).left, congrArg Over.Hom.left (lift_snd s x), ?_⟩
    rw [← Over.comp_left, c.natural, lift_fst, lift_snd]

theorem orbit (s : T ⟶ H) (x : T ⟶ Y) : c.Orbit x.left (c.act s x).left :=
  (c.orbit_iff x _).mpr ⟨s, rfl⟩

theorem refl (x : U ⟶ Y.left) : c.Orbit x x := by
  let z : Over.mk (x ≫ Y.hom) ⟶ Y := Over.homMk x rfl
  exact (c.orbit_iff z _).mpr ⟨1, by rw [c.one]; rfl⟩

variable {c} {x y z : U ⟶ Y.left}

theorem Orbit.pre (h : c.Orbit x y) (f : V ⟶ U) : c.Orbit (f ≫ x) (f ≫ y) := by
  obtain ⟨t, rfl, rfl⟩ := h
  exact ⟨f ≫ t, Category.assoc _ _ _, Category.assoc _ _ _⟩

theorem Orbit.trans (h : c.Orbit x y) (g : c.Orbit y z) : c.Orbit x z := by
  let a : Over.mk (x ≫ Y.hom) ⟶ Y := Over.homMk x rfl
  obtain ⟨s, rfl⟩ := (c.orbit_iff a _).mp h
  obtain ⟨t, rfl⟩ := (c.orbit_iff (c.act s a) _).mp g
  exact (c.orbit_iff a _).mpr ⟨t * s, by rw [c.mul]⟩

end PointAction

end Surfaces.Eff
