/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Jacobian

/-! # Leading coefficients of alternating derivations at a prime

For a split residue map with principal kernel, choose a tuple
with the fewest entries outside the constants and the parameter.
At most one transverse entry and one curve derivative can survive.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Function

variable {k R F : Type u} [Field k] [CommRing R] [Field F] {n : ℕ}

omit [CommRing R] in
/-- A tuple minimizing the number of entries outside a specified subset.
Every good replacement of a bad entry annihilates its value. -/
theorem minimal_entries (f : (Fin n → R) → F) (good : R → Prop)
    (nz : ∃ y, f y ≠ 0) :
    ∃ y, f y ≠ 0 ∧ ∀ i, ¬ good (y i) → ∀ a, good a → f (update y i a) = 0 := by
  classical
  let s (y : Fin n → R) := Finset.univ.filter fun i ↦ ¬ good (y i)
  have ex : ∃ m, ∃ y, f y ≠ 0 ∧ (s y).card = m := ⟨_, nz.choose, nz.choose_spec, rfl⟩
  obtain ⟨y, hy, card⟩ := Nat.find_spec ex
  refine ⟨y, hy, fun i hi a ha ↦ ?_⟩
  by_contra ne
  have lt : s (update y i a) ⊂ s y := by
    apply Finset.ssubset_iff_exists_subset_erase.mpr
    refine ⟨i, by simp [s, hi], ?_⟩
    intro j hj
    by_cases ji : j = i
    · subst j
      simp [s, ha] at hj
    simpa [s, update_of_ne ji, ji] using hj
  exact (not_lt.mpr (Nat.find_min' ex ⟨_, ne, rfl⟩)) (card ▸ Finset.card_lt_card lt)

structure ResidueSymbol (ρ : R →+* F) (n : ℕ) where
  value : (Fin n → R) → F
  alt : ∀ y i j, i ≠ j → y i = y j → value y = 0
  add : ∀ y i a b, value (update y i (a + b)) = value (update y i a) + value (update y i b)
  mul : ∀ y i a b, value (update y i (a * b)) =
    ρ a * value (update y i b) + ρ b * value (update y i a)

namespace ResidueSymbol

variable {ρ : R →+* F} (V : ResidueSymbol ρ n) (σ : F →+* R)
  (split : ∀ z, ρ (σ z) = z) (t : R) (zero : ρ t = 0)
  (ker : ∀ a, ρ a = 0 → t ∣ a)

include split ker in
theorem decomposition (a : R) : ∃ b : R, a = σ (ρ a) + t * b := by
  obtain ⟨b, h⟩ := ker (a - σ (ρ a)) (by rw [map_sub, split, sub_self])
  exact ⟨b, by rw [← h]; abel⟩

variable [Algebra k F]

@[expose] def basic (k : Type u) [Field k] [Algebra k F] (σ : F →+* R) (t : R) (z : R) : Prop :=
  z = t ∨ ∃ a : k, σ (algebraMap k F a) = z

include split in
theorem derivative (y : Fin n → R) (i : Fin n)
    (van : ∀ a, basic k σ t a → V.value (update y i a) = 0) :
    ∃ D : Derivation k F F, ∀ z, V.value (update y i (σ z)) = D z := by
  let φ (z : F) := V.value (update y i (σ z))
  have add (a b : F) : φ (a + b) = φ a + φ b := by simp only [φ, map_add, V.add]
  have mul (a b : F) : φ (a * b) = a * φ b + b * φ a := by
    simp only [φ, map_mul, V.mul, split]
  let d : F →ₗ[k] F :=
    { toFun := φ
      map_add' := add
      map_smul' := fun a b ↦ by
        have z : φ (algebraMap k F a) = 0 := van _ (.inr ⟨a, rfl⟩)
        change φ (a • b) = a • φ b
        rw [Algebra.smul_def, Algebra.smul_def, mul, z, mul_zero, add_zero] }
  exact ⟨Derivation.mk' d mul, fun _ ↦ rfl⟩

include split ker zero in
theorem transverse (y : Fin n → R) (i : Fin n)
    (van : ∀ a, basic k σ t a → V.value (update y i a) = 0)
    (δ : Derivation k F F) (span : ∀ D : Derivation k F F, ∃ c : F, D = c • δ) :
    ∃ c : F, ∀ a, V.value (update y i a) = c * δ (ρ a) := by
  obtain ⟨D, h⟩ := V.derivative σ split t y i van
  obtain ⟨c, rfl⟩ := span D
  refine ⟨c, fun a ↦ ?_⟩
  obtain ⟨b, eq⟩ := decomposition σ split t ker a
  conv_lhs => rw [eq, V.add, V.mul, zero, van t (Or.inl rfl), h]
  simp

end ResidueSymbol


namespace ResidueSymbol

variable {ρ : R →+* F} (V : ResidueSymbol ρ n) (σ : F →+* R)
  (split : ∀ z, ρ (σ z) = z) (t : R) (zero : ρ t = 0)
  (ker : ∀ a, ρ a = 0 → t ∣ a)
  [Algebra k F] (δ : Derivation k F F)
  (span : ∀ D : Derivation k F F, ∃ c : F, D = c • δ)

include zero in
/-- Change the local parameter at its unique position in the tuple. -/
theorem change_parameter (y : Fin n → R) (ne : V.value y ≠ 0) :
    ∃ e : ℕ, (e = 0 ∨ e = 1) ∧
      ∀ (A : Subring R) (u : R) (y' : Fin n → R), u * t ∈ A →
        (∀ i, y i = t → y' i = t) → (∀ i, y i ≠ t → y' i ∈ A) →
        ∃ z, (∀ i, z i ∈ A) ∧ V.value z = ρ u ^ e * V.value y' := by
  by_cases h : ∃ i, y i = t
  · obtain ⟨i, hi⟩ := h
    refine ⟨1, .inr rfl, fun A u y' hu same mem ↦ ⟨update y' i (u * t), fun j ↦ ?_, ?_⟩⟩
    · by_cases ji : j = i
      · simpa [ji]
      rw [update_of_ne ji]
      exact mem j (fun hj ↦ ne (V.alt y j i ji (hj.trans hi.symm)))
    rw [V.mul, zero, zero_mul, add_zero, pow_one]
    congr 2
    exact (congrArg (update y' i) (same i hi).symm).trans (update_eq_self _ _)
  push Not at h
  exact ⟨0, .inl rfl, fun _ _ y' _ _ mem ↦ ⟨y', fun i ↦ mem i (h i), by rw [pow_zero, one_mul]⟩⟩

include split zero ker span in
theorem leading_coefficient (m : ℕ) (nz : ∃ y, V.value y ≠ 0) :
    ∃ (d : ℕ) (c : F), (d = m ∨ d = m + 1) ∧ c ≠ 0 ∧
      ∀ (A : Subring R) (B : Subring F) (u : R), u * t ∈ A →
        (∀ z ∈ B, σ z ∈ A) → (∀ a, algebraMap k F a ∈ B) →
        (∃ z ∈ B, δ z ≠ 0 ∧ (δ z)⁻¹ ∈ B) →
        (∀ y, (∀ i, y i ∈ A) → ρ u ^ m * V.value y ∈ B) →
        ρ u ^ d * c ∈ B := by
  obtain ⟨y, ne, van⟩ := minimal_entries V.value (basic k σ t) nz
  obtain ⟨e, he, adjust⟩ := V.change_parameter t zero y ne
  have bound : m + e = m ∨ m + e = m + 1 := by omega
  by_cases all : ∀ i, basic k σ t (y i)
  · refine ⟨m + e, V.value y, bound, ne, fun A B u ut lift const _ reg ↦ ?_⟩
    obtain ⟨z, hz, eq⟩ := adjust A u y ut (fun _ h ↦ h) (by
      intro i hi
      obtain ⟨a, ha⟩ := (all i).resolve_left hi
      exact ha ▸ lift _ (const a))
    have a := reg z hz
    rw [eq, ← mul_assoc, ← pow_add] at a
    exact a
  push Not at all
  obtain ⟨i, hi⟩ := all
  obtain ⟨c, hc⟩ := V.transverse σ split t zero ker y i (van i hi) δ span
  have nc : c * δ (ρ (y i)) ≠ 0 := by rw [← hc, update_eq_self]; exact ne
  have other (j : Fin n) (ji : j ≠ i) : basic k σ t (y j) := by
    by_contra hj
    have z : δ (ρ (y j)) = 0 := by
      have e := V.alt (update y i (y j)) j i ji (by rw [update_of_ne ji, update_self])
      rw [hc] at e
      exact (mul_eq_zero.mp e).resolve_left (left_ne_zero_of_mul nc)
    obtain ⟨b, hb⟩ := V.transverse σ split t zero ker y j (van j hj) δ span
    have eq := hb (y j)
    rw [update_eq_self, z, mul_zero] at eq
    exact ne eq
  refine ⟨m + e, c, bound, left_ne_zero_of_mul nc, fun A B u ut lift const diff reg ↦ ?_⟩
  obtain ⟨w, hw, nw, iw⟩ := diff
  obtain ⟨z, hz, eq⟩ := adjust A u (update y i (σ w)) ut (by
    intro j hj
    have ji : j ≠ i := by rintro rfl; exact hi (.inl hj)
    rw [update_of_ne ji, hj]) (by
    intro j hj
    by_cases ji : j = i
    · rw [ji, update_self]
      exact lift _ hw
    rw [update_of_ne ji]
    obtain ⟨a, ha⟩ := (other j ji).resolve_left hj
    exact ha ▸ lift _ (const a))
  have a := B.mul_mem (reg z hz) iw
  rw [eq, hc, split, ← mul_assoc, ← pow_add, ← mul_assoc, mul_assoc _ (δ w),
    mul_inv_cancel₀ nw, mul_one] at a
  exact a

end ResidueSymbol

end Surfaces.Eff
