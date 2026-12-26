/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ChartOrder

/-! # Sections on an affine chart modulo the total transform -/

public section

open IsLocalRing

namespace Surfaces.Eff.QuadraticTransform

variable {R B : Type*} [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B]
  {x y : R} {t : B} {I : Ideal R} {d : ℕ}

local notation "𝔪" => maximalIdeal R
local notation "φ" => algebraMap R B

/-- Reduce high powers of t with the initial form, then repeat one level
deeper in the exceptional parameter until its power belongs to I. -/
theorem chart_reduction (gen : 𝔪 = Ideal.span {x, y}) (chart : φ x * t = φ y)
    (mono : Algebra.adjoin R {t} = ⊤) (order : I ≤ 𝔪 ^ d)
    (maximal : ¬ I ≤ 𝔪 ^ (d + 1)) (primary : ∃ n : ℕ, 𝔪 ^ n ≤ I)
    (N : Submodule R B) (small : ∀ a ∈ 𝔪, φ a ∈ N) (kill : ∀ a ∈ I, ∀ b : B, φ a * b ∈ N)
    (b : B) : φ x ^ d * b ∈ N := by
  have hx : x ∈ 𝔪 := gen.symm ▸ Ideal.subset_span (by simp)
  have hy : y ∈ 𝔪 := gen.symm ▸ Ideal.subset_span (by simp)
  obtain ⟨a, ha, na⟩ := Set.not_subset.mp maximal
  obtain ⟨j, hj, u, hu, w, hw, z, e⟩ := initial gen chart (order ha) na
  obtain ⟨m, hm⟩ := primary
  suffices ∀ l k : ℕ, m ≤ k + l → d ≤ k → ∀ v : B, φ x ^ k * v ∈ N from
    this m d (by omega) le_rfl b
  intro l
  induction l with
  | zero =>
    intro k hk _ v
    have h := hm (Ideal.pow_le_pow_right (show m ≤ k by omega) (Ideal.pow_mem_pow hx k))
    simpa only [map_pow] using kill _ h v
  | succ l deeper =>
    intro k hk kd v
    have deep := deeper (k + 1) (by omega) (by omega)
    let f := LinearMap.mulLeft R (φ x ^ k)
    suffices (⊤ : Submodule R B) ≤ N.comap f from this (Submodule.mem_top : v ∈ ⊤)
    rw [← Algebra.top_toSubmodule, ← mono, Algebra.adjoin_eq_span]
    apply Submodule.span_le.mpr
    intro r hr
    obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.mp hr
    change φ x ^ k * t ^ n ∈ N
    clear hr
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases lt : n < j
      · have mem : x ^ (k - n) * y ^ n ∈ 𝔪 := by
          apply Ideal.mul_mem_right
          exact Ideal.pow_mem_of_mem _ hx _ (by omega)
        have h := small _ mem
        rw [map_mul, map_pow, map_pow, ← chart, mul_pow, ← mul_assoc, ← pow_add,
          Nat.sub_add_cancel (by omega : n ≤ k)] at h
        exact h
      let q := φ x ^ k * t ^ (n - j)
      have low : q * w ∈ N := by
        suffices Low R t j ≤ N.comap (LinearMap.mulLeft R q) from this hw
        apply Submodule.span_le.mpr
        rintro _ ⟨i, hi, rfl⟩
        change φ x ^ k * t ^ (n - j) * t ^ i ∈ N
        rw [mul_assoc, ← pow_add]
        exact ih (n - j + i) (by omega)
      have relation := kill a ha (φ x ^ (k - d) * t ^ (n - j))
      have id : φ a * (φ x ^ (k - d) * t ^ (n - j)) =
          u • (φ x ^ k * t ^ n) + q * w + φ x ^ (k + 1) * (t ^ (n - j) * z) := by
        rw [e, Algebra.smul_def, show φ x ^ d * (φ u * t ^ j + w + φ x * z) *
            (φ x ^ (k - d) * t ^ (n - j)) =
            (φ x ^ (k - d) * φ x ^ d) * t ^ (n - j) * (φ u * t ^ j + w + φ x * z) by ring,
          ← pow_add, Nat.sub_add_cancel kd]
        dsimp [q]
        rw [show φ u * (φ x ^ k * t ^ n) = φ u * (φ x ^ k * (t ^ (n - j) * t ^ j)) by
          rw [← pow_add, Nat.sub_add_cancel (by omega : j ≤ n)]]
        ring
      rw [id, Submodule.add_mem_iff_left _ (deep _), Submodule.add_mem_iff_left _ low] at relation
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp hu
      simpa only [← mul_smul, hv, one_smul] using N.smul_mem v relation

end Surfaces.Eff.QuadraticTransform
