/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.OrbitTransport
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty

/-! # The descent datum of an equivariant scheme above a torsor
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

open Limits

namespace FiniteTorsor

variable (h : FiniteTorsor d v) (e : Equivariant c d π)

include h e

/-- Normalization and the cocycle condition both follow from uniqueness
of transport in the orbit relation. -/
theorem datum_exists :
    ∃ D : TauCeti.DescentDatum v.left (Over.mk π.left),
      c.Orbit (pullback.snd v.left (π.left ≫ v.left)) D.act := by
  let p := pullback.fst v.left (π.left ≫ v.left)
  let q := pullback.snd v.left (π.left ≫ v.left)
  obtain ⟨t, ⟨ht, fac⟩, _⟩ := h.transport e p q pullback.condition
  refine ⟨⟨t, fac, ?_, ?_⟩, ht⟩
  · let l := pullback.lift π.left (𝟙 Y.left) (show π.left ≫ v.left = _ from
      (Category.id_comp _).symm)
    change l ≫ t = 𝟙 _
    have r : l ≫ q = 𝟙 _ := pullback.lift_snd ..
    have m := ht.pre l
    rw [r] at m
    apply (h.transport e π.left (𝟙 Y.left) (by rw [Category.id_comp])).unique
    · exact ⟨m, by rw [Category.assoc, fac]; exact pullback.lift_fst ..⟩
    · exact ⟨c.refl _, Category.id_comp _⟩
  · let a := pullback.fst v.left (p ≫ v.left)
    let b := pullback.snd v.left (p ≫ v.left)
    have z : a ≫ v.left = b ≫ p ≫ v.left := pullback.condition
    have et : a ≫ v.left = (b ≫ t) ≫ π.left ≫ v.left := by
      rw [Category.assoc, ← Category.assoc t, fac, z]
    have eq : a ≫ v.left = (b ≫ q) ≫ π.left ≫ v.left := by
      rw [Category.assoc, z]
      exact congrArg (b ≫ ·) pullback.condition
    have step (x : _ ⟶ Y.left) (w : a ≫ v.left = x ≫ π.left ≫ v.left) :
        c.Orbit x (pullback.lift a x w ≫ t) ∧ (pullback.lift a x w ≫ t) ≫ π.left = a := by
      have m := ht.pre (pullback.lift a x w)
      rw [show pullback.lift a x w ≫ q = x from pullback.lift_snd ..] at m
      exact ⟨m, by rw [Category.assoc, fac]; exact pullback.lift_fst ..⟩
    have m := step (b ≫ t) et
    exact (h.transport e a (b ≫ q) eq).unique
      ⟨(ht.pre b).trans m.1, m.2⟩ (step (b ≫ q) eq)

end FiniteTorsor

end Surfaces.Eff
