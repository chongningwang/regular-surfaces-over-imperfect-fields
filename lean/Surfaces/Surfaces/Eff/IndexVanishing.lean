/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AlphaBound

/-! # Vanishing and descent at index at least two
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A : Model k} {p n e m : ℕ}
  {T H D G : SchemeWeilDivisor A.X}

@[expose] def indexFactor (p m : ℕ) : ℕ := 1 + (p - 1) * m

theorem indexFactor_ge (hp : 1 < p) : m + 1 ≤ indexFactor p m := by
  unfold indexFactor
  have := Nat.mul_le_mul_right m (show 1 ≤ p - 1 by omega)
  omega

theorem canonical_twist (A : Model k) (p m : ℕ) :
    A.regular.pairing (-(A.K - (p - 1) • (m • (-A.K)))) =
      indexFactor p m • A.regular.pairing (-A.K) := by
  rw [neg_sub, sub_eq_add_neg, map_add, map_nsmul, map_nsmul, indexFactor, add_smul,
    one_smul, mul_smul, add_comm]

variable [Fact p.Prime] [CharP k p]

theorem IndexRelation.vanishing (rel : IndexRelation A H G n) (pt : PositiveEnd A)
    (mult : EffectiveMultiple A.regular H D e) (hn : 2 ≤ n) (le : e ≤ n)
    (geom : SurfaceGeometryIn.{u} p) : A.regular.middle A.K = 0 := by
  by_contra nz
  have irreg : 0 < A.regular.middle (- -A.K) := by
    rw [neg_neg]
    exact (A.regular.middle_nonneg _).lt_of_ne (Ne.symm nz)
  obtain ⟨j, last⟩ := pt.last pt.anti irreg
  obtain ⟨c⟩ := last.cover (p := p)
  have := c.b.characteristic
  have th := geom c.b.F
  obtain ⟨r⟩ := c.resolve th.toResolutionTheory pt.1
  have src : A.regular.pairing (-(A.K - (p - 1) • (j • (-A.K)))) =
      (indexFactor p j * n) • A.regular.pairing H +
      A.regular.pairing (indexFactor p j • G) := by
    rw [canonical_twist, rel.canonical, smul_add, mul_smul, map_nsmul]
  obtain ⟨_, _, _, b, d, -⟩ :=
    r.relation (rel.positive pt) mult (scaled_effective rel.eff _) src
  obtain ⟨_, test⟩ := r.test pt fun i ↦ by
    rw [map_nsmul]; exact smul_nonneg (Nat.zero_le _) (pt.anti i).le
  have lo : 2 * n ≤ indexFactor p j * n :=
    Nat.mul_le_mul_right n ((Nat.succ_le_succ last.positive).trans
      (indexFactor_ge (Fact.out : p.Prime).one_lt))
  rcases surface_program th.program r.can test with ruling | ⟨Z, run, endpt⟩
  · obtain ⟨g⟩ := ruling
    have := b.ruling_bound test g
    omega
  obtain ⟨_, _, _, next, md, -⟩ := b.transport d run
  have bound := next.bound endpt md
  have := (next.sharp endpt md (by omega) geom).2.1
  omega

theorem IndexRelation.trivial (rel : IndexRelation A H G n) (pt : PositiveEnd A)
    (mult : EffectiveMultiple A.regular H D e) (hn : 2 ≤ n) (le : e ≤ n)
    (geom : SurfaceGeometryIn.{u} p) {L : LineBundleClass A.X} (num : NumTrivial k A.X L) :
    L = 1 := by
  obtain ⟨_, t⟩ := pt.2.2
  by_contra ne
  exact (t.irregular A.serre num ne).ne' (rel.vanishing pt mult hn le geom)

theorem AlphaResolution.trivial {c : AlphaCover k p T} (r : AlphaResolution A c)
    (geom : SurfaceGeometryIn.{u} p) (pt : PositiveEnd A) (nef : ∀ i, 0 ≤ row A.regular i T)
    (pos : ∀ i, 0 < row A.regular i H) (mult : EffectiveMultiple A.regular H D e)
    (eff : ∀ i, 0 ≤ G i) (src : A.regular.pairing (-(A.K - (p - 1) • T)) =
      n • A.regular.pairing H + A.regular.pairing G)
    (hn : 2 ≤ n) (le : e ≤ n)
    {M : LineBundleClass r.R.Y} (num : NumTrivial c.b.F r.R.Y M) : M = 1 := by
  have := c.b.characteristic
  obtain ⟨_, _, _, rel, mlt, -⟩ := r.relation pos mult eff src
  obtain ⟨_, t⟩ := r.test pt nef
  rcases surface_program (geom c.b.F).program r.can t with ruling | ⟨Z, run, endpt⟩
  · obtain ⟨g⟩ := ruling
    exact rel.ruling_trivial t g hn num
  obtain ⟨f, L, _, _, nL, eq⟩ := run_descent run.reaches num
  obtain ⟨_, _, _, next, md, -⟩ := rel.transport mlt run
  rw [eq, next.trivial endpt md hn le geom nL, pullback_one]

end Surfaces.Eff
