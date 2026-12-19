/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Main

/-! # Characteristic-dependent sufficient hypotheses for eff 1.1 and 1.5

The two small primes need the full normalization argument. In characteristic
five the large-prime power lemma suffices. Canonical base change enters case C
only for triviality in characteristic at least seven.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff.Strict

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP k p]

/-- Only the argument in characteristics two and three needs the Abel map
and elimination over the auxiliary fields in the field-limit argument. -/
structure SmallInputs (p : ℕ) [Fact p.Prime] : Prop where
  normality : ∀ (F : Type u) [Field F] [CharP F p], RootNormality F p
  abel : ∀ (F : Type u) [Field F] [CharP F p], CurveAbel F
  eliminate : ∀ (F : Type u) [Field F] [CharP F p], Elimination (AlgebraicClosure F)

/-- Sufficient inputs for the full case C statement, also for noncanonical lines. -/
theorem trivial_case (geom : SurfaceGeometryIn.{u} p) (test : RootNormality k p)
    (small : p = 2 ∨ p = 3 → SmallInputs.{u} p)
    (change : 7 ≤ p → ∀ (F K : Type u) [Field F] [Field K] [CharP F p] [Algebra F K],
      CanonicalBaseChange F K)
    (h : RegularSurface k X) {ω : InvertibleSheaf X} (can : IsCanonical k X ω)
    (num : NumTrivial k X (mk ω)) (nn : ¬ GeomNormal k X) (alb : TrivialAlbanese k X)
    {L : LineBundleClass X} (line : NumTrivial k X L) :
    L ^ p = 1 ∧ (7 ≤ p → L = 1) := by
  refine ⟨?_, fun hp ↦ caseC_large hp geom test (change hp) h can num nn line⟩
  by_cases hp : 5 ≤ p
  · exact caseC_large_power hp test geom h can num nn line
  have prime := Fact.out (p := p.Prime)
  have low := prime.two_le
  have four : p ≠ 4 := fun eq ↦ (by decide : ¬ Nat.Prime 4) (eq ▸ prime)
  have t := small (by omega)
  exact caseC_power ⟨geom, t.normality, t.abel, t.eliminate⟩ h can num nn alb line

/-- For the power bound alone the ruling needs no dualizing sheaf on
the base curve. Its characteristic is already given. -/
theorem nef_power (geom : SurfaceGeometryIn.{u} p) (test : RootNormality k p)
    (abel : CurveAbel k) (h : RegularSurface k X)
    {ω : InvertibleSheaf X} (can : IsCanonical k X ω)
    (nef : TestDegrees k X ω (· ≤ 0)) (nonzero : ¬ NumTrivial k X (mk ω))
    (alb : TrivialAlbanese k X) {L : LineBundleClass X} (num : NumTrivial k X L) :
    L ^ p = 1 := by
  obtain ⟨D, rep⟩ := h.line_surjective (mk ω)
  let A : Model k := ⟨X, inferInstance, h, D, h.serreTheory can rep⟩
  have canonical : CanonicalModel A := ⟨ω, can, rep⟩
  have anti : A.AntiNef := Model.antiNef_of_degrees rep nef
  obtain ⟨U, t⟩ := negative_test_of_nef h (K := D) anti (by rwa [rep])
  rcases surface_program (geom k).program canonical t with ruled | ⟨Z, run, pt⟩
  · by_cases e : L = 1
    · rw [e, one_pow]
    obtain ⟨r⟩ := ruled
    rcases r.nef_bound canonical geom anti num e with flat | ⟨_, triv⟩
    · have bad := r.nonsmooth A.regular abel alb (by rw [flat.1]; decide)
      obtain ⟨M, eq⟩ := r.descent A.serre num
      have pow := curve_power test (r.base_constants A.regular) flat.1 bad
        (r.base_degree A.serre num eq)
      rw [eq, ← pullback_pow, pow, pullback_one]
    exact triv
  obtain ⟨f, P, _, _, n, eq⟩ := run_descent run.reaches num
  rw [show L = pullback f P from eq, ← pullback_pow, pt.picard geom n, pullback_one]

/-- The nef assertion requires no smooth surface classification input. -/
theorem nef (geom : SurfaceGeometryIn.{u} p) (test : RootNormality k p)
    (dual : 7 ≤ p → CurveDuality k) (abel : CurveAbel k)
    (small : p = 2 ∨ p = 3 → SmallInputs.{u} p)
    (change : 7 ≤ p → ∀ (F K : Type u) [Field F] [Field K] [CharP F p] [Algebra F K],
      CanonicalBaseChange F K) : NefBound k X p := by
  intro _ h ω can anti alb nn L line
  by_cases zero : NumTrivial k X (mk ω)
  · obtain ⟨pow, large⟩ := trivial_case geom test small change h can zero nn alb line
    exact ⟨large, fun _ ↦ pow⟩
  refine ⟨fun hp ↦ ?_, fun _ ↦ nef_power geom test abel h can anti zero alb line⟩
  exact (nef_nontrivial geom test (dual hp) abel h can anti zero alb line).2 (by omega)

/-- Case A uses classification and elimination just over the chosen algebraic
closure. Case B uses surface inputs. Only the small primes need the extra
curve input in case C. -/
theorem main (s : SurfaceInputs.{u} p)
    (elim : Elimination (AlgebraicClosure k))
    (ruling : RuledClassification (AlgebraicClosure k))
    (euler : RationalEuler (AlgebraicClosure k))
    (cls : SmoothClassification (AlgebraicClosure k))
    (small : p = 2 ∨ p = 3 → SmallInputs.{u} p) : MainTheorem k X p := by
  intro _ h ω can test
  have num := (numTrivial_mk ω).mpr test
  have g := s.geometry (AlgebraicClosure k)
  have a : ResolutionInputs k (AlgebraicClosure k) :=
    ⟨g.resolutionExists, elim, g.canonical, s.change k _, WeilRestriction.cartier g.restrict⟩
  refine ⟨caseA a ruling euler cls h can num, caseB s h can num, ?_⟩
  intro nn alb
  obtain ⟨pow, large⟩ :=
    trivial_case s.geometry (s.normality k) small (fun _ ↦ s.change) h can num nn alb num
  exact ⟨large, fun _ ↦ pow⟩

end Surfaces.Eff.Strict
