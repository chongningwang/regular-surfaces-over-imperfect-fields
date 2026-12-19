/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CaseCLarge
public import Surfaces.Eff.Power
public import Surfaces.Eff.NefNontrivial
public import Surfaces.Eff.CaseB

/-! # The bounds for numerically trivial lines on geometrically nonnormal surfaces

We separate the stronger large-characteristic conclusion from the
single-power bound. A nonzero anticanonical numerical class uses the
nef ruling argument instead.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

/-- Common classical hypotheses for the two nonnormal cases. -/
structure NonnormalInputs (p : ℕ) [Fact p.Prime] : Prop extends SurfaceInputs.{u} p where
  abel : ∀ (F : Type u) [Field F] [CharP F p], CurveAbel F
  eliminate : ∀ (F : Type u) [Field F] [CharP F p], Elimination (AlgebraicClosure F)

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP k p]

theorem NonnormalInputs.power (th : NonnormalInputs.{u} p) : PowerInputs.{u} p :=
  ⟨th.geometry, th.normality, th.abel, th.eliminate⟩

/-- Case C for all numerically trivial line bundles. -/
theorem caseC (th : NonnormalInputs.{u} p) (h : RegularSurface k X)
    {ω : InvertibleSheaf X} (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (nn : ¬ GeomNormal k X) (tr : TrivialAlbanese k X) {L : LineBundleClass X}
    (line : NumTrivial k X L) : L ^ p = 1 ∧ (7 ≤ p → L = 1) :=
  ⟨caseC_power th.power h can num nn tr line, fun hp ↦
    caseC_large hp th.geometry (th.normality k) th.change h can num nn line⟩

/-- Theorem `thm:nef-anticanonical`, in its stronger form with the
p-th power valid without a restriction to the three small primes. -/
theorem nef_picard (th : NonnormalInputs.{u} p) (dual : CurveDuality k)
    (h : RegularSurface k X) {ω : InvertibleSheaf X}
    (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0))
    (alb : TrivialAlbanese k X) (nn : ¬ GeomNormal k X)
    {L : LineBundleClass X} (num : NumTrivial k X L) : L ^ p = 1 ∧ (7 ≤ p → L = 1) := by
  by_cases zero : NumTrivial k X (mk ω)
  · exact caseC th h can zero nn alb num
  obtain ⟨pow, large⟩ := nef_nontrivial th.geometry (th.normality k) dual (th.abel k) h can nef
    zero alb num
  exact ⟨pow, fun _ ↦ large (by omega)⟩

theorem nef_bound (th : NonnormalInputs.{u} p) (dual : CurveDuality k) :
    NefBound k X p := by
  intro _ h ω can nef alb nn L line
  obtain ⟨pow, large⟩ := nef_picard th dual h can nef alb nn line
  exact ⟨large, fun _ ↦ pow⟩

end Surfaces.Eff
