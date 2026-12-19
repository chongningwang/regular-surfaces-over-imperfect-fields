/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RulingComparison
public import Surfaces.Eff.AlphaBound

/-! # A canonical twist on a ruling forces characteristic two

Twisting the anticanonical class by a line from the base does not change
its fiber degree. On the normalized additive cover, the canonical formula
therefore forces the first twist in characteristic two. The cover
trivializes all numerically trivial lines.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A : Model k} {p m : ℕ} [Fact p.Prime] [CharP k p]
  {H : SchemeWeilDivisor A.X}

namespace NegativeRuling

variable (g : NegativeRuling k A.X A.K) (can : CanonicalModel A)
  (geom : SurfaceGeometryIn.{u} p) (nef : ∀ i, 0 ≤ row A.regular i (-A.K))
  (nonneg : ∀ i, 0 ≤ row A.regular i H) (big : 0 < A.regular.pairing H H)
  (base : ∃ M, A.regular.line (A.K + H) = pullback g.g M)

include g can geom nef nonneg big base

theorem alpha (hm : 0 < m) (c : AlphaCover k p (m • H)) :
    p = 2 ∧ m = 1 ∧ ∀ L, NumTrivial k A.X L → pullback c.b.f L = 1 := by
  have := c.b.characteristic
  obtain ⟨r⟩ := c.resolve (geom c.b.F).toResolutionTheory can
  obtain ⟨U, test⟩ := g.test A.regular
  obtain ⟨b, j, fac⟩ := g.factor r.R.regular (geom c.b.F).stein r.map c.b.v r.square
  obtain ⟨J, jr⟩ := r.R.regular.line_surjective (pullback r.map (A.regular.line (-A.K)))
  obtain ⟨D, dr⟩ := r.R.regular.line_surjective (pullback r.map (A.regular.line H))
  have nj := r.nef nef jr
  have nd := r.nef nonneg dr
  obtain ⟨high, pos⟩ := r.big_nef test nonneg big dr
  obtain ⟨M, line⟩ := base
  have lift : r.R.regular.line (-J + D) = pullback b.g (pullback j M) := by
    rw [r.R.regular.line_add, line_neg, jr, dr, ← pullback_inv, ← line_neg, neg_neg,
      ← pullback_mul, ← A.regular.line_add, line, pullback_comp, pullback_comp, fac]
  have eq := b.vertical r.R.regular lift
  rw [map_add, map_neg, neg_add_eq_zero] at eq
  have comp : r.R.regular.line (r.K + r.B) = r.R.regular.line (-(J + ((p - 1) * m) • D)) := by
    have e : A.K - (p - 1) • (m • H) = -(-A.K + ((p - 1) * m) • H) := by
      rw [mul_smul]
      abel
    rw [r.lift, pullback_comp, e, line_neg, A.regular.line_add, line_nsmul, line_neg r.R.regular,
      r.R.regular.line_add, line_nsmul, jr, dr, pullback_inv, pullback_mul, pullback_pow]
  have hp := (Fact.out : p.Prime).one_lt
  have pn : 0 < (p - 1) * m := Nat.mul_pos (by omega) hm
  obtain ⟨one, all⟩ := b.comparison r.model.serre nj nd high (pos b) eq r.eff pn comp
  have u := le_mul_of_one_le_right (Nat.zero_le (p - 1)) hm
  have v := le_mul_of_one_le_left (Nat.zero_le m) (show 1 ≤ p - 1 by omega)
  exact ⟨by omega, by omega, fun L num ↦ r.inject (all _ (r.pull num))⟩

theorem twist (irreg : 0 < A.regular.middle (-H)) :
    p = 2 ∧ ∃ c : AlphaCover k p H, ∀ L, NumTrivial k A.X L → pullback c.b.f L = 1 := by
  obtain ⟨U, t⟩ := g.test A.regular
  obtain ⟨m, last⟩ := last_of_eventually (nef_vanishing can t nonneg big) irreg
  obtain ⟨c⟩ := last.cover (p := p)
  obtain ⟨two, rfl, trivial⟩ := g.alpha can geom nef nonneg big base last.positive c
  refine ⟨two, ?_⟩
  exact (one_smul ℕ H) ▸ (show ∃ a : AlphaCover k p ((1 : ℕ) • H),
    ∀ L, NumTrivial k A.X L → pullback a.b.f L = 1 from ⟨c, trivial⟩)

end NegativeRuling

end Surfaces.Eff
