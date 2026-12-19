/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NormalResolution

/-! # The geometrically normal case

Proposition geo-normal, including characteristic zero, and the geometrically
normal part of the bound for numerically trivial line bundles.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  [Algebra.IsAlgebraic k K] [IsAlgClosed K] {X : Scheme.{u}} [X.Over (Spec (.of k))]

theorem rational_trivial (euler : RationalEuler K) {S : Scheme.{u}} [S.Over (Spec (.of K))]
    (h : RegularSurface K S) (r : RationalSurface K S)
    {Ω : InvertibleSheaf S} (can : IsCanonical K S Ω)
    {E : SchemeWeilDivisor S} (eff : ∀ i, 0 ≤ E i) (ne : E ≠ 0)
    (n : NumTrivial K S (mk Ω * h.line E)) {M : LineBundleClass S}
    (m : NumTrivial K S M) : M = 1 :=
  (picard_alternatives h can (by rw [euler h r]; decide) eff n m).resolve_right
    (fun z ↦ ne z.1)

/-- Eff, case A. No characteristic restriction is needed. -/
theorem caseA (input : ResolutionInputs k K) (ruled : RuledClassification K)
    (euler : RationalEuler K) (classify : SmoothClassification K)
    (h : RegularSurface k X) {ω : InvertibleSheaf X} (can : IsCanonical k X ω)
    (num : NumTrivial k X (mk ω)) (n : GeomNormal k X) : mk ω ^ 12 = 1 := by
  have := Extend.proper K h
  have := isNoetherian_of_finiteType (Extend.base k K X)
  obtain ⟨A, Ω, F, m, factors, c, supp, eq⟩ := normal_resolution input h n can
  apply from_resolution h n A
  have u := on_resolution h A num
  have amp := Extend.ample K h
  by_cases ne : F = 0
  · rw [ne, A.regular.line_zero, mul_one] at eq
    rw [← eq] at u ⊢
    exact classify A.regular Ω c u
  have rat := (rational_or_crepant amp ruled m factors c supp eq u).resolve_right ne
  have eff := correction_effective amp m c supp eq
  rw [rational_trivial euler A.regular rat c eff ne (eq.symm ▸ u) u, one_pow]

/-- The characteristic-zero branch only uses the smooth case. -/
theorem casePerfect [PerfectField k] (change : CanonicalBaseChange k K)
    (classify : SmoothClassification K) (h : RegularSurface k X)
    {ω : InvertibleSheaf X} (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω)) :
    mk ω ^ 12 = 1 := by
  let _ := Extend.over k K X
  have := h.proper
  have := h.integral
  have r := Extend.perfect K h
  have := r.proper
  apply descend_power _ (field_injective (Extend.square k K X))
  have u := num.over (Extend.fst k K X) (Extend.square k K X).w
  rw [pullback_mk] at u ⊢
  exact classify r _ (change h ω can) u

/-- The trivial-target instance of Albanese base change for geometrically
integral proper schemes with exact constants (eff, Lemma Alb-eq-dim (1)). -/
@[expose] def AlbaneseChange (k K : Type u) [Field k] [Field K] [Algebra k K] : Prop :=
  ∀ {S : Scheme.{u}} [S.Over (Spec (.of k))] [IsProper (S ↘ Spec (.of k))]
    [GeometricallyIntegral (S ↘ Spec (.of k))],
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections k S) → TrivialAlbanese k S →
      let _ := Extend.over k K S
      TrivialAlbanese K (Extend k K S)

theorem noether_positive (formula : NoetherFormula K) {S : Scheme.{u}} [S.Over (Spec (.of K))]
    (h : RegularSurface K S) {Ω : InvertibleSheaf S} (can : IsCanonical K S Ω)
    (alb : TrivialAlbanese K S) (num : NumTrivial K S (mk Ω)) :
    0 < chi K (1 : LineBundleClass S) := by
  obtain ⟨D, hd⟩ := h.line_surjective (mk Ω)
  obtain ⟨b, eq⟩ := formula h Ω D can hd alb
  rw [numTrivial_pair h (A := D) (hd.symm ▸ num)] at eq
  omega

/-- Resolve only once. Riemann–Roch and duality can be used on the resolution,
because the two pullbacks are injective on line-bundle classes. -/
theorem normal_alternatives (input : ResolutionInputs k K) (ruled : RuledClassification K)
    (euler : RationalEuler K) (formula : NoetherFormula K) (change : AlbaneseChange k K)
    (h : RegularSurface k X) {ω : InvertibleSheaf X} (can : IsCanonical k X ω)
    (num : NumTrivial k X (mk ω)) (n : GeomNormal k X) (alb : TrivialAlbanese k X)
    {L : LineBundleClass X} (l : NumTrivial k X L) : L = 1 ∨ L = mk ω := by
  have := h.proper
  have := n.integral h
  let _ := Extend.over k K X
  have := n _ _ _ (Extend.square k K X)
  have := (n.integral h).geometrically_isIntegral _ _ _ (Extend.square k K X)
  have := Extend.proper K h
  have := isNoetherian_of_finiteType (Extend.base k K X)
  obtain ⟨A, Ω, F, m, factors, c, supp, eq⟩ := normal_resolution input h n can
  have u := on_resolution h A num
  have amp := Extend.ample K h
  have eff := correction_effective amp m c supp eq
  have pos : 0 < chi K (1 : LineBundleClass A.Y) := by
    rcases rational_or_crepant amp ruled m factors c supp eq u with r | zero
    · rw [euler A.regular r]
      decide
    rw [zero, A.regular.line_zero, mul_one] at eq
    exact noether_positive formula A.regular c
      (resolution_trivial (A := A) factors (change h.constants alb)) (eq.symm ▸ u)
  have := h.integral
  have := A.regular.integral
  have inj := (modification_injective A.σ).comp (field_injective (Extend.square k K X))
  rcases picard_alternatives A.regular c pos eff (eq.symm ▸ u) (on_resolution h A l)
      with one | ⟨zero, same⟩
  · left
    apply inj
    rw [Function.comp_apply, Function.comp_apply, pullback_one, pullback_one, one]
  · right
    rw [zero, A.regular.line_zero, mul_one] at eq
    exact inj (same.trans eq)

theorem normal_picard (input : ResolutionInputs k K) (ruled : RuledClassification K)
    (euler : RationalEuler K) (formula : NoetherFormula K) (change : AlbaneseChange k K)
    (h : RegularSurface k X) {ω : InvertibleSheaf X} (can : IsCanonical k X ω)
    (num : NumTrivial k X (mk ω)) (n : GeomNormal k X) (alb : TrivialAlbanese k X)
    {L : LineBundleClass X} (l : NumTrivial k X L) : L ^ 2 = 1 := by
  have := h.proper
  exact square_of_two (normal_alternatives input ruled euler formula change h can num n alb l)
    (normal_alternatives input ruled euler formula change h can num n alb (l.pow _))

end Surfaces.Eff
