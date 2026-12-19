/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TwistExistence
public import Surfaces.Eff.RulingRoot

/-! # The exceptional numerical case of a nef ruling

The construction works on the original regular surface and after the
normalized change. In the latter situation the same root gives a single
power on the original surface.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A : Model k} {L : LineBundleClass A.X}
  {p : ℕ} [Fact p.Prime] [CharP k p]

/-- The remaining numerical possibility has genus one and both invariants zero. -/
@[expose] def GenusOneException (A : Model k) (r : NegativeRuling k A.X A.K) : Prop :=
  Scheme.genus k r.B = 1 ∧ A.regular.pairing A.K A.K = 0 ∧
  chi k (1 : LineBundleClass A.X) = 0

theorem NegativeRuling.alternative (r : NegativeRuling k A.X A.K)
    (can : CanonicalModel A) (geom : SurfaceGeometryIn.{u} p) (nef : A.AntiNef)
    (num : NumTrivial k A.X L) (ne : L ≠ 1) :
    GenusOneException A r ∨ p = 2 ∧ ∃ D : SchemeWeilDivisor A.X, (∀ i, 0 ≤ D i) ∧
      ∃ c : AlphaCover k p (-A.K + D), ∀ M, NumTrivial k A.X M → pullback c.b.f M = 1 := by
  obtain ⟨D, eff, ⟨M, rep⟩, nn, irreg, sq, cond⟩ :=
    r.find_twist A.serre (r.positive_genus A.serre num ne)
  obtain ⟨U, t⟩ := r.test A.regular
  have ks := t.nef_square A.serre nef
  rw [map_neg A.regular.pairing, LinearMap.neg_apply, map_neg, neg_neg] at ks
  by_cases flat : GenusOneException A r
  · exact .inl flat
  have pos : 0 < A.regular.pairing (-A.K + D) (-A.K + D) := by
    simp only [map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply,
      A.regular.pairing_comm D A.K, sq]
    unfold GenusOneException at flat
    omega
  have nonneg (i) : 0 ≤ row A.regular i (-A.K + D) := by
    rw [map_add]; exact add_nonneg (nef i) (nn i)
  have high : 0 < A.regular.middle (-(-A.K + D)) := by
    obtain ⟨ω, dual, line⟩ := can
    rwa [A.regular.middle_dual dual line, sub_neg_eq_add, add_neg_cancel_left]
  obtain ⟨two, c, triv⟩ := r.twist can geom nef nonneg pos
    ⟨M, by rwa [add_neg_cancel_left]⟩ high
  exact .inr ⟨two, D, eff, c, triv⟩

theorem NegativeRuling.nef_bound (r : NegativeRuling k A.X A.K) (can : CanonicalModel A)
    (geom : SurfaceGeometryIn.{u} p) (nef : A.AntiNef) (num : NumTrivial k A.X L)
    (ne : L ≠ 1) : GenusOneException A r ∨ p = 2 ∧ L ^ p = 1 := by
  rcases r.alternative can geom nef num ne with flat | ⟨two, _, -, c, triv⟩
  · exact .inl flat
  exact .inr ⟨two, c.b.descend A.regular (triv L num)⟩

variable {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {ω : InvertibleSheaf X} {P : LineBundleClass X}

theorem ResolvedChange.ruled_case (m : ResolvedChange h p ω) (geom : SurfaceGeometryIn.{u} p)
    {Z : Model m.b.F} (run : m.model.Reaches Z) (r : NegativeRuling m.b.F Z.X Z.K)
    (can : CanonicalModel Z) (nef : Z.AntiNef) (num : NumTrivial k X P) :
    P ^ p = 1 ∨ GenusOneException Z r := by
  have := m.b.characteristic
  obtain ⟨g, M, modif, -, n, eq, cmp⟩ := discrepancy_descent run (m.pull num)
  by_cases t : M = 1
  · exact .inl (m.descend (by rw [eq, t, pullback_one]))
  rcases r.alternative can geom nef n t with flat | ⟨_, D, eff, c, triv⟩
  · exact .inr flat
  exact .inl (m.via_twist g cmp eff c eq (triv M n))

end Surfaces.Eff
