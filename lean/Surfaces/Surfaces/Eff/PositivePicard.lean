/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.IndexVanishing

/-! # Numerically trivial line bundles on the positive endpoint

The first normalized additive cover kills all such classes. The initial
surface has no irregularity in characteristic at least five.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A : Model k} {p m e : ℕ} [Fact p.Prime] [CharP k p]
  {D : SchemeWeilDivisor A.X} {L : LineBundleClass A.X}

theorem PositiveEnd.nef_twist (pt : PositiveEnd A) (m : ℕ) (i) :
    0 ≤ row A.regular i (m • (-A.K)) := by
  rw [map_nsmul]
  exact smul_nonneg (Nat.zero_le _) (pt.anti i).le

theorem PositiveEnd.index_bound (pt : PositiveEnd A) (geom : SurfaceGeometryIn.{u} p)
    (last : LastTwist A.regular (-A.K) m)
    (mult : EffectiveMultiple A.regular (-A.K) D e) : indexFactor p m ≤ e + 2 :=
  last.index geom pt (fun i ↦ (pt.anti i).le) pt.anti mult
    (G := 0) (fun _ ↦ le_rfl) (by rw [canonical_twist, map_zero, add_zero])

theorem PositiveEnd.cover_trivial (pt : PositiveEnd A) (geom : SurfaceGeometryIn.{u} p)
    (last : LastTwist A.regular (-A.K) m) (c : AlphaCover k p (m • (-A.K)))
    (num : NumTrivial k A.X L) : pullback c.b.f L = 1 := by
  obtain ⟨P, mult⟩ := pt.effective last
  have := c.b.characteristic
  obtain ⟨r⟩ := c.resolve (geom c.b.F).toResolutionTheory pt.1
  have le : m + 1 ≤ indexFactor p m := indexFactor_ge (Fact.out : p.Prime).one_lt
  apply r.inject
  exact r.trivial geom pt (pt.nef_twist _) pt.anti mult (G := 0) (fun _ ↦ le_rfl)
    (by rw [canonical_twist, map_zero, add_zero]) ((Nat.succ_le_succ last.positive).trans le)
    le (r.pull num)

theorem PositiveEnd.picard (pt : PositiveEnd A) (geom : SurfaceGeometryIn.{u} p)
    (num : NumTrivial k A.X L) : L ^ p = 1 := by
  by_cases eq : L = 1
  · rw [eq, one_pow]
  obtain ⟨m, last⟩ := pt.last_canonical num eq
  obtain ⟨c⟩ := last.cover (p := p)
  exact c.b.descend A.regular (pt.cover_trivial geom last c num)

theorem PositiveEnd.regularity (pt : PositiveEnd A) (hp : 5 ≤ p)
    (geom : SurfaceGeometryIn.{u} p) : A.regular.middle A.K = 0 := by
  by_contra ne
  have irreg : 0 < A.regular.middle (- -A.K) := by
    rw [neg_neg]; exact (A.regular.middle_nonneg _).lt_of_ne (Ne.symm ne)
  obtain ⟨m, last⟩ := pt.last pt.anti irreg
  obtain ⟨D, mult⟩ := pt.effective last
  have hi := pt.index_bound geom last mult
  unfold indexFactor at hi
  have lo := Nat.mul_le_mul_right m (show 4 ≤ p - 1 by omega)
  have := last.positive
  omega

theorem PositiveEnd.large_trivial (pt : PositiveEnd A) (hp : 5 ≤ p)
    (geom : SurfaceGeometryIn.{u} p) (num : NumTrivial k A.X L) : L = 1 := by
  obtain ⟨_, test⟩ := pt.2.2
  by_contra ne
  exact (test.irregular A.serre num ne).ne' (pt.regularity hp geom)

end Surfaces.Eff
