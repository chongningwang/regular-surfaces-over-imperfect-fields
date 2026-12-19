/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RuledTwist
public import Surfaces.Eff.CurveCorrection
public import Surfaces.Eff.NefTest

/-! # The nef case with numerically nontrivial canonical class

The ruling argument uses only negative canonical fiber degree. In the
exceptional case, the base has genus one and must be nonsmooth since
the Albanese is trivial. No geometric nonnormality hypothesis is needed.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {K : SchemeWeilDivisor X} {p : ℕ} [Fact p.Prime] [CharP k p]

theorem NegativeRuling.nef_picard {A : Model k} (r : NegativeRuling k A.X A.K)
    (can : CanonicalModel A) (geom : SurfaceGeometryIn.{u} p) (test : RootNormality k p)
    (dual : CurveDuality k) (abel : CurveAbel k) (nef : A.AntiNef)
    (alb : TrivialAlbanese k A.X) {L : LineBundleClass A.X} (num : NumTrivial k A.X L)
    (ne : L ≠ 1) : (p = 2 ∨ p = 3) ∧ L ^ p = 1 := by
  rcases r.nef_bound can geom nef num ne with flat | ⟨two, triv⟩
  · have bad := r.nonsmooth A.regular abel alb (by rw [flat.1]; decide)
    have const := r.base_constants A.regular
    obtain ⟨M, e⟩ := r.descent A.serre num
    have t := curve_power test const flat.1 bad (r.base_degree A.serre num e)
    exact ⟨genus_one_characteristic test dual const flat.1 bad,
      by rw [e, ← pullback_pow, t, pullback_one]⟩
  exact ⟨.inl two, triv⟩

theorem nef_nontrivial (geom : SurfaceGeometryIn.{u} p) (test : RootNormality k p)
    (dual : CurveDuality k) (abel : CurveAbel k) (h : RegularSurface k X)
    {ω : InvertibleSheaf X} (can : IsCanonical k X ω)
    (nef : TestDegrees k X ω (· ≤ 0)) (nonzero : ¬ NumTrivial k X (mk ω))
    (alb : TrivialAlbanese k X) {L : LineBundleClass X} (num : NumTrivial k X L) :
    L ^ p = 1 ∧ (5 ≤ p → L = 1) := by
  obtain ⟨D, rep⟩ := h.line_surjective (mk ω)
  let A : Model k := ⟨X, inferInstance, h, D, h.serreTheory can rep⟩
  have canonical : CanonicalModel A := ⟨ω, can, rep⟩
  have anti : A.AntiNef := Model.antiNef_of_degrees rep nef
  obtain ⟨U, t⟩ := negative_test_of_nef h (K := D) anti (by rwa [rep])
  rcases surface_program (geom k).program canonical t with ruled | ⟨Z, run, pt⟩
  · by_cases e : L = 1
    · exact ⟨by rw [e, one_pow], fun _ ↦ e⟩
    obtain ⟨r⟩ := ruled
    obtain ⟨small, pow⟩ := r.nef_picard canonical geom test dual abel anti alb num e
    exact ⟨pow, by omega⟩
  obtain ⟨f, P, _, _, n, eq⟩ := run_descent run.reaches num
  rw [show L = pullback f P from eq, ← pullback_pow, pt.picard geom n, pullback_one]
  exact ⟨rfl, fun hp ↦ by rw [pt.large_trivial hp geom n, pullback_one]⟩

end Surfaces.Eff
