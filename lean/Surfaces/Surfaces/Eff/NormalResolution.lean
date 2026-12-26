/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalChange
public import Surfaces.Eff.Dichotomy

/-! # Constructing the comparison on a geometric resolution

The field can have infinite imperfection degree. The spreading and Frobenius
arguments prove constancy along exceptional fibers in positive characteristic.
Over a perfect field regularity suffices.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  [Algebra.IsAlgebraic k K] [IsAlgClosed K] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Exactly the geometric inputs used to produce a minimal model and
compare the canonical bundles. -/
structure ResolutionInputs (k K : Type u) [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] : Prop where
  resolution : ResolutionExists K
  elimination : Elimination K
  canonical : CanonicalExists K
  restrict : CanonicalRestriction K

theorem GeomNormal.exceptional (n : GeomNormal k X) (h : RegularSurface k X)
    (elim : Elimination K) {R : Scheme.{u}} [IsIntegral R]
    (m : R ⟶ Extend k K X) [IsModification m] :
    ContractsRationally (Extend.base k K X) m := by
  intro P π
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hz
  · have : Fact (ringChar k).Prime := ⟨hp⟩
    exact exceptional_positive (spreadModification k K) elim (ringChar k) h n m π
  · have : CharP k 0 := ringChar.eq_iff.mp hz
    have := CharP.charP_to_charZero k
    let _ := Extend.over k K X
    exact exceptional_regular elim (Extend.perfect K h) m π

variable {Z : Scheme.{u}} [Z.Over (Spec (.of K))]

theorem resolution_trivial [IsNormalScheme Z] [IsIntegral Z]
    {A : Desingularization (Z ↘ Spec (.of K))}
    (factors : ContractsRationally (Z ↘ Spec (.of K)) A.σ) (t : TrivialAlbanese K Z) :
    TrivialAlbanese K A.Y := by
  have := A.regular.integral
  apply trivialAlbanese_of_constant A.regular.constants
  intro Q π ab a ha
  obtain ⟨b, hb, rfl⟩ := factors.descend ab.noRationalCurves a (ha.trans A.comm.symm)
  exact (t.constant ab hb).anti (by
    rintro _ ⟨x, rfl⟩
    exact ⟨A.σ x, rfl⟩)

theorem normal_resolution (input : ResolutionInputs k K) (h : RegularSurface k X)
    (n : GeomNormal k X) {ω : InvertibleSheaf X} (can : IsCanonical k X ω) :
    ∃ (A : Desingularization (Extend.base k K X)) (Ω : InvertibleSheaf A.Y)
      (F : SchemeWeilDivisor A.Y), A.Minimal ∧ ContractsRationally (Extend.base k K X) A.σ ∧
      IsCanonical K A.Y Ω ∧ Exceptional.Supported A.σ F ∧
      mk Ω * A.regular.line F = pullback A.σ (pullback (Extend.fst k K X) (mk ω)) := by
  let _ := Extend.over k K X
  have := n _ _ _ (Extend.square k K X)
  have := (n.integral h).geometrically_isIntegral _ _ _ (Extend.square k K X)
  have : IsProper (Extend k K X ↘ Spec (.of K)) := Extend.proper K h
  have := Extend.proper K h
  obtain ⟨B⟩ := input.resolution (Extend.base k K X) (Extend.dimension K h) (Extend.ample K h)
  obtain ⟨A, -, -, minimal⟩ := B.exists_minimal
  have := A.regular.integral
  obtain ⟨Ω, c⟩ := input.canonical A.regular
  obtain ⟨F, supp, eq⟩ := input.restrict A _ Ω (canonicalBaseChange k K h ω can) c
  exact ⟨A, Ω, F, minimal, n.exceptional h input.elimination A.σ, c, supp,
    by rw [pullback_mk (Extend.fst k K X) ω]; exact eq⟩

omit [IsAlgClosed K] in
/-- Numerical tests pulled all the way to an arbitrary desingularization. -/
theorem on_resolution (h : RegularSurface k X) (A : Desingularization (Extend.base k K X))
    {L : LineBundleClass X} (n : NumTrivial k X L) :
    NumTrivial K A.Y (pullback A.σ (pullback (Extend.fst k K X) L)) := by
  have := h.proper
  have := A.regular.proper
  let _ := Extend.over k K X
  have : IsProper (Extend k K X ↘ Spec (.of K)) := Extend.proper K h
  exact (n.over (Extend.fst k K X) (Extend.square k K X).w).map A.σ A.comm

omit [Algebra.IsAlgebraic k K] [IsAlgClosed K] in
theorem from_resolution (h : RegularSurface k X) (n : GeomNormal k X)
    (A : Desingularization (Extend.base k K X)) {L : LineBundleClass X} {m : ℕ}
    (eq : pullback A.σ (pullback (Extend.fst k K X) L) ^ m = 1) : L ^ m = 1 := by
  have := h.proper
  have := h.integral
  have := A.regular.integral
  have := n _ _ _ (Extend.square k K X)
  have := (n.integral h).geometrically_isIntegral _ _ _ (Extend.square k K X)
  exact descend_power _ (field_injective (Extend.square k K X))
    (descend_power _ (modification_injective A.σ) eq)

end Surfaces.Eff
