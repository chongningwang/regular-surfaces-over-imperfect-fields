/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AlphaIndex
public import Surfaces.Eff.LargeCharacteristic

/-! # Bounding the index after taking roots

The bound propagates to an arbitrary last nonvanishing twist. A second
application to the unique prime at equality forces its constant field
to be the ground field.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A : Model k} {p n e m : ℕ}
  {T H D G : SchemeWeilDivisor A.X}

abbrev SurfaceGeometryIn (p : ℕ) : Prop :=
  ∀ (F : Type u) [Field F] [CharP F p], SurfaceGeometry F

theorem AlphaResolution.bound {c : AlphaCover k p T} (r : AlphaResolution A c)
    (th : SurfaceTheory c.b.F) (pt : PositiveEnd A) (nef : ∀ i, 0 ≤ row A.regular i T)
    (pos : ∀ i, 0 < row A.regular i H) (mult : EffectiveMultiple A.regular H D e)
    (eff : ∀ i, 0 ≤ G i) (src : A.regular.pairing (-(A.K - (p - 1) • T)) =
      n • A.regular.pairing H + A.regular.pairing G) : n ≤ e + 2 := by
  obtain ⟨_, _, _, rel, mlt, -⟩ := r.relation pos mult eff src
  obtain ⟨J, t⟩ := r.test pt nef
  rcases surface_program th r.can t with ruling | ⟨Z, run, endpt⟩
  · obtain ⟨g⟩ := ruling
    exact (rel.ruling_bound t g).trans (by omega)
  exact rel.bound_run mlt run endpt

variable [Fact p.Prime] [CharP k p]

theorem LastTwist.index (last : LastTwist A.regular T m)
    (geom : SurfaceGeometryIn.{u} p) (pt : PositiveEnd A)
    (nef : ∀ i, 0 ≤ row A.regular i T)
    (pos : ∀ i, 0 < row A.regular i H) (mult : EffectiveMultiple A.regular H D e)
    (eff : ∀ i, 0 ≤ G i)
    (src : A.regular.pairing (-(A.K - (p - 1) • (m • T))) =
      n • A.regular.pairing H + A.regular.pairing G) : n ≤ e + 2 := by
  obtain ⟨c⟩ := last.cover (p := p)
  have := c.b.characteristic
  have th := geom c.b.F
  obtain ⟨r⟩ := c.resolve th.toResolutionTheory pt.1
  exact r.bound th.program pt (fun i ↦ by
    rw [map_nsmul]; exact smul_nonneg (Nat.zero_le _) (nef i)) pos mult eff src

theorem IndexRelation.sharp_vanishing (rel : IndexRelation A H G n)
    (pt : PositiveEnd A) (mult : EffectiveMultiple A.regular H D e)
    (top : n = e + 2) (geom : SurfaceGeometryIn.{u} p) : A.regular.middle (-D) = 0 := by
  by_contra ne
  have pos (i) : 0 < row A.regular i D := by
    rw [mult.degree]
    exact mul_pos (Int.natCast_pos.mpr mult.pos) (rel.positive pt i)
  obtain ⟨j, last⟩ := pt.last pos ((A.regular.middle_nonneg _).lt_of_ne (Ne.symm ne))
  have key : A.regular.pairing (-(A.K - (p - 1) • (j • D))) =
      (n + (p - 1) * j * e) • A.regular.pairing H + A.regular.pairing G := by
    rw [neg_sub, sub_eq_add_neg, map_add, rel.canonical, map_nsmul, map_nsmul, mult.multiple,
      add_smul, mul_smul, mul_smul]
    abel
  have le := last.index geom pt (fun i ↦ (pos i).le) (rel.positive pt) mult rel.eff key
  have gt := Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
    last.positive) mult.pos
  omega

theorem IndexRelation.sharp (rel : IndexRelation A H G n) (pt : PositiveEnd A)
    (mult : EffectiveMultiple A.regular H D e) (top : n = e + 2)
    (geom : SurfaceGeometryIn.{u} p) :
    G = 0 ∧ e = 1 ∧ A.regular.pairing H H = 1 := by
  obtain ⟨zero, i, eq, val⟩ := rel.equality pt mult top
  have van := rel.sharp_vanishing pt mult top geom
  rw [eq] at van
  rw [weight_of_ideal_vanishing A.regular i van] at val
  have he := Int.natCast_pos.mpr mult.pos
  have b := rel.big
  have : (e : ℤ) = 1 := by nlinarith
  rw [this, one_mul] at val
  exact ⟨zero, by exact_mod_cast this, val⟩

end Surfaces.Eff
