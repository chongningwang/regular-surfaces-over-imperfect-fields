/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.GeometricChains
import all Surfaces.Geonormal.GeometricChains
public import Surfaces.Eff.Descent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # Crepancy, the K3 case and smoothness in Theorem 8.1 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {ω : InvertibleSheaf X} {p : ℕ}

abbrev Geometric (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] :=
  Extend k (AlgebraicClosure k) X

abbrev MinimalModel (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] :=
  Desingularization (Extend.base k (AlgebraicClosure k) X)

/-- A nonsmooth surface has a nonregular geometric stalk. -/
theorem singularOfNotSmooth (h : RegularSurface k X) (bad : ¬ Smooth (X ↘ Spec (.of k))) :
    ∃ y : Geometric k X, Singular y := by
  by_contra! all
  have := Extend.proper (AlgebraicClosure k) h
  have : ∀ y : Geometric k X, IsRegularLocalRing ((Geometric k X).presheaf.stalk y) :=
    fun y ↦ of_not_not (all y)
  have sm := Scheme.Hom.smooth_of_isRegularLocalRing_stalk (Extend.base k (AlgebraicClosure k) X)
  apply bad
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (Extend.square k (AlgebraicClosure k) X).flip
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ sm

/-- The identification supplied by crepancy and base change for the canonical sheaf. -/
def CanonicalComparison (ω : InvertibleSheaf X) (T : MinimalModel k X) : Prop :=
  ∀ h : IsK3 (AlgebraicClosure k) (T.Y ↘ Spec (.of (AlgebraicClosure k))),
    let _ := h.smoothOfRelativeDimension
    let _ := SmoothOfRelativeDimension.smooth 2 (T.Y ↘ Spec (.of (AlgebraicClosure k)))
    pullback T.σ (pullback (Extend.fst k (AlgebraicClosure k) X) (mk ω)) =
      mk (FiniteLocallyFreeSheaf.det
        (FiniteLocallyFreeSheaf.relativeDifferentials (AlgebraicClosure k) T.Y))

theorem canonicalOfK3 [IsIntegral (Geometric k X)] [IsNormalScheme (Geometric k X)]
    (h : RegularSurface k X) (T : MinimalModel k X) (eq : CanonicalComparison ω T)
    (k3 : IsK3 (AlgebraicClosure k) (T.Y ↘ Spec (.of (AlgebraicClosure k)))) :
    mk ω = 1 := by
  have := h.proper
  have := h.integral
  have := T.regular.integral
  have := T.modification
  apply field_injective (Extend.square k (AlgebraicClosure k) X)
  apply modification_injective T.σ
  rw [pullback_one, pullback_one]
  exact (eq k3).trans k3.mk_det_relativeDifferentials_eq_one

/-- Geometric inputs after establishing crepancy on a minimal resolution. -/
structure ResolutionProfile (p : ℕ) (T : MinimalModel k X) where
  points : Finset (Geometric k X)
  singular : ∀ y, y ∈ points ↔ Singular y
  exponent : Geometric k X → ℕ
  chains : ∀ y ∈ points, 0 < exponent y ∧ TypeA T y (p ^ exponent y - 1)
  rho : ℕ
  betti : ℕ
  independent : Nat.card (Exceptional.Vertex T.σ) + 1 ≤ rho
  cycleClass : rho ≤ betti
  bound : betti ≤ 22
  high : 13 ≤ betti → IsK3 (AlgebraicClosure k) (T.Y ↘ Spec (.of (AlgebraicClosure k)))
  splitting : ∀ y : Geometric k X, (Singular y → ∃ n, TypeA T y n) →
    StrongFRegular p ((Geometric k X).presheaf.stalk y)

namespace ResolutionProfile

variable {T : MinimalModel k X} (D : ResolutionProfile p T)

theorem rankBound :
    ∑ y ∈ D.points, (p ^ D.exponent y - 1) ≤ 21 := by
  have le := chainRank T D.points (fun y ↦ p ^ D.exponent y - 1)
    (fun y hy ↦ (D.chains y hy).2)
  have := D.independent
  have := D.cycleClass
  have := D.bound
  exact le.trans (by omega)

include D in
theorem stronglyRegular (y : Geometric k X) :
    StrongFRegular p ((Geometric k X).presheaf.stalk y) :=
  D.splitting y fun sing ↦ ⟨_, (D.chains y ((D.singular y).mpr sing)).2⟩

theorem uniqueChain (large : 13 ≤ p) (y : Geometric k X) (sing : Singular y) :
    TypeA T y (p - 1) ∧ (∀ z : Geometric k X, Singular z → z = y) ∧ p ≤ D.rho := by
  have mem := (D.singular y).mpr sing
  have all := D.chains
  obtain ⟨one, -, unique⟩ := exceptionalRanks D.points D.exponent large
    (fun x hx ↦ (all x hx).1) (D.rankBound) y mem
  have chain := (all y mem).2
  rw [one, pow_one] at chain
  refine ⟨chain, fun z hz ↦ unique z ((D.singular z).mpr hz), ?_⟩
  have le := chainRank T {y} (fun _ ↦ p - 1) (by
    intro z hz
    rw [Finset.mem_singleton] at hz
    exact hz.symm ▸ chain)
  rw [Finset.sum_singleton] at le
  have := D.independent
  omega

include D in
theorem classification [IsIntegral (Geometric k X)] [IsNormalScheme (Geometric k X)]
    (h : RegularSurface k X) (prime : p.Prime) (large : 13 ≤ p)
    (compare : CanonicalComparison ω T) (bad : ¬ Smooth (X ↘ Spec (.of k))) :
    (p = 13 ∨ p = 17 ∨ p = 19) ∧
    (∃ y : Geometric k X, Singular y ∧ TypeA T y (p - 1) ∧
      ∀ z : Geometric k X, Singular z → z = y) ∧
    IsK3 (AlgebraicClosure k) (T.Y ↘ Spec (.of (AlgebraicClosure k))) ∧
    LineBundleClass.mk ω = 1 := by
  obtain ⟨y, sing⟩ := singularOfNotSmooth h bad
  obtain ⟨chain, unique, low⟩ := D.uniqueChain large y sing
  have := D.cycleClass
  have := D.bound
  have k3 := D.high (by omega)
  exact ⟨residualCharacteristic prime large (by omega), ⟨y, sing, chain, unique⟩, k3,
    canonicalOfK3 h T compare k3⟩

end ResolutionProfile
end Surfaces.Geonormal
