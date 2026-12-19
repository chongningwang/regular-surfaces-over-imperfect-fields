/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ResidueSymbol

/-! # Removing the pole of an alternating derivation

At the generic point of a divisor multiply by the mth power
of a parameter and reduce. At a local chart the parameter changes
by a unit. The resulting scalars transform by the power m or m+1.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Function

variable {k R F L : Type u} [Field k] [CommRing R] [Field F] [Field L] {n : ℕ}
  (ρ : R →+* F) (j : R →+* L) (inj : Injective j) (J : MultiDerivation L n)

include inj in
theorem MultiDerivation.residue (b : L) (reg : ∀ y, b * J (j ∘ y) ∈ j.range) :
    ∃ V : ResidueSymbol ρ n, ∀ y a, j a = b * J (j ∘ y) → V.value y = ρ a := by
  choose f eq using reg
  change ∀ y, j (f y) = b * J (j ∘ y) at eq
  refine ⟨⟨ρ ∘ f, ?_, ?_, ?_⟩, fun y a ha ↦ congrArg ρ (inj ((eq y).trans ha.symm))⟩
  · intro y i l ne same
    have h : f y = 0 := inj (by rw [eq, J.alt _ i l ne (congrArg j same), mul_zero, map_zero])
    rw [comp_apply, h, map_zero]
  · intro y i a c
    have h : f (update y i (a + c)) = f (update y i a) + f (update y i c) := by
      apply inj
      simp only [map_add, eq, comp_update, J.add, mul_add]
    simp only [comp_apply, h, map_add]
  · intro y i a c
    have h : f (update y i (a * c)) = a * f (update y i c) + c * f (update y i a) := by
      apply inj
      simp only [map_add, map_mul, eq, comp_update, J.mul]
      ring
    simp only [comp_apply, h, map_add, map_mul]

variable [Algebra k F]

include inj in
theorem MultiDerivation.leading_power (σ : F →+* R) (split : ∀ z, ρ (σ z) = z)
    (t : R) (zero : ρ t = 0) (ker : ∀ a, ρ a = 0 → t ∣ a)
    (δ : Derivation k F F) (span : ∀ D : Derivation k F F, ∃ c : F, D = c • δ)
    (m : ℕ) (reg : ∀ y, j t ^ m * J (j ∘ y) ∈ j.range)
    (sharp : ∃ y a, j a = j t ^ m * J (j ∘ y) ∧ IsUnit a) :
    ∃ (d : ℕ) (c : F), (d = m ∨ d = m + 1) ∧ c ≠ 0 ∧
      ∀ (A : Subring R) (B : Subring F) (u : R), u * t ∈ A →
        (∀ z ∈ B, σ z ∈ A) → (∀ a, algebraMap k F a ∈ B) →
        (∃ z ∈ B, δ z ≠ 0 ∧ (δ z)⁻¹ ∈ B) →
        (∀ y, (∀ i, y i ∈ A) → ∃ a, j a = j (u * t) ^ m * J (j ∘ y) ∧ ρ a ∈ B) →
        ρ u ^ d * c ∈ B := by
  obtain ⟨V, eq⟩ := J.residue ρ j inj (j t ^ m) reg
  obtain ⟨y, a, ha, unit⟩ := sharp
  have nz : V.value y ≠ 0 := by rw [eq y a ha]; exact (unit.map ρ).ne_zero
  obtain ⟨d, c, de, nc, coeff⟩ :=
    V.leading_coefficient σ split t zero ker δ span m ⟨y, nz⟩
  refine ⟨d, c, de, nc, fun A B u ut lift const diff bound ↦
    coeff A B u ut lift const diff (fun z hz ↦ ?_)⟩
  obtain ⟨b, hb⟩ := reg z
  obtain ⟨w, hw, mem⟩ := bound z hz
  have we : u ^ m * b = w := by
    apply inj
    rw [hw, map_mul, map_mul, map_pow, hb, mul_pow, mul_assoc]
  rw [eq z b hb, ← map_pow, ← map_mul, we]
  exact mem

end Surfaces.Eff
