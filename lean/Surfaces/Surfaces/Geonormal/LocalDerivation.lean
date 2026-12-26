/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! # A derivation with a unit value in the proof of Corollary 8.5 -/

public section
namespace Surfaces.Geonormal

open IsLocalRing

variable {K R : Type*} [Field K] [CommRing R] [IsLocalRing R]

/-- Projection onto a free quotient of differentials produces the local
parameter required by 8.3, after subtracting a scalar and rescaling. -/
theorem derivationParameter [Algebra K R]
    (residue : ∀ x : R, ∃ a : K, x - algebraMap K R a ∈ maximalIdeal R)
    (π : KaehlerDifferential K R →ₗ[R] R) (surj : Function.Surjective π) :
    ∃ (D : Derivation K R R) (t : R), t ∈ maximalIdeal R ∧ D t = 1 := by
  let D := π.compDer (KaehlerDifferential.D K R)
  have unit : ∃ x, IsUnit (D x) := by
    by_contra! all
    have le : (⊤ : Submodule R (KaehlerDifferential K R)) ≤
        Submodule.comap π (maximalIdeal R) := by
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact (mem_maximalIdeal (D x)).mpr (all x)
    obtain ⟨w, hw⟩ := surj 1
    have h : π w ∈ maximalIdeal R := le (Submodule.mem_top (x := w))
    rw [hw] at h
    exact (mem_maximalIdeal 1).mp h isUnit_one
  obtain ⟨x, u, hu⟩ := unit
  obtain ⟨a, ha⟩ := residue x
  refine ⟨(↑u⁻¹ : R) • D, _, ha, ?_⟩
  simp [map_sub, Derivation.map_algebraMap, ← hu]

/-- The remaining local inputs are the coefficient field, the differential
quotient and the estimate for a positive-genus point admitting a slice. -/
structure LocalEstimate (K R : Type*) [Field K] [CommRing R] [IsLocalRing R]
    (p g : ℕ) where
  algebra : Algebra K R
  residue : let _ := algebra; ∀ x : R, ∃ a : K, x - algebraMap K R a ∈ maximalIdeal R
  projection : let _ := algebra; KaehlerDifferential K R →ₗ[R] R
  surjective : let _ := algebra; Function.Surjective projection
  lower : let _ := algebra; ∀ (D : Derivation K R R) (t : R),
    t ∈ maximalIdeal R → D t = 1 → p / 6 ≤ g

theorem LocalEstimate.bound {p g : ℕ} (e : LocalEstimate K R p g) : p / 6 ≤ g := by
  let _ := e.algebra
  obtain ⟨D, t, ht, one⟩ := derivationParameter e.residue e.projection e.surjective
  exact e.lower D t ht one

end Surfaces.Geonormal
