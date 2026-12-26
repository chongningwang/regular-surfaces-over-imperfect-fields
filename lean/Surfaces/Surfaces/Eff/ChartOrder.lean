/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowupStalk
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Quotient

/-! # Initial form on a two-generator blowup chart -/

public section

open IsLocalRing

namespace Surfaces.Eff.QuadraticTransform

variable {R B : Type*} [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B]
  {x y : R} {t : B}

local notation "𝔪" => maximalIdeal R
local notation "φ" => algebraMap R B

private theorem split_power (gen : 𝔪 = Ideal.span {x, y}) (d : ℕ)
    {a : R} (ha : a ∈ 𝔪 ^ (d + 1)) :
    ∃ b ∈ 𝔪 ^ d, ∃ c : R, a = x * b + y ^ (d + 1) * c := by
  have le (n : ℕ) : 𝔪 ^ (n + 1) ≤ Ideal.span {x} * 𝔪 ^ n ⊔ Ideal.span {y ^ (n + 1)} := by
    induction n with
    | zero => rw [pow_zero, pow_one, pow_one, Ideal.one_eq_top, Ideal.mul_top, gen,
        Ideal.span_insert]
    | succ n ih =>
      rw [pow_succ' 𝔪 (n + 1)]
      nth_rw 1 [gen]
      rw [Ideal.span_insert, Ideal.sup_mul]
      refine sup_le le_sup_left ?_
      apply le_trans (mul_le_mul_right ih (Ideal.span {y}))
      rw [Ideal.mul_sup, mul_left_comm, Ideal.span_singleton_mul_span_singleton, ← pow_succ']
      apply sup_le_sup _ le_rfl
      apply mul_le_mul_right
      rw [pow_succ']
      exact mul_le_mul_left (by rw [gen, Ideal.span_insert]; exact le_sup_right) _
  obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.mp (le d ha)
  obtain ⟨b, hb, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hv
  exact ⟨b, hb, c, e.symm⟩

/-- A polynomial in the chart coordinate with degree strictly less than n. -/
@[expose] def Low (R : Type*) [CommRing R] [Algebra R B] (t : B) (n : ℕ) : Submodule R B :=
  Submodule.span R {b | ∃ i : ℕ, i < n ∧ t ^ i = b}

private theorem expand (gen : 𝔪 = Ideal.span {x, y}) (chart : φ x * t = φ y)
    {d : ℕ} {a : R} (ha : a ∈ 𝔪 ^ d) :
    ∃ w ∈ Low R t (d + 1), φ a = φ x ^ d * w := by
  induction d generalizing a with
  | zero =>
    refine ⟨a • (1 : B), Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨0, by decide, pow_zero _⟩), by simp [Algebra.smul_def]⟩
  | succ d ih =>
    obtain ⟨b, hb, c, rfl⟩ := split_power gen d ha
    obtain ⟨w, hw, e⟩ := ih hb
    refine ⟨w + c • t ^ (d + 1), Submodule.add_mem _ ?_
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨d + 1, by omega, rfl⟩)), ?_⟩
    · exact (Submodule.span_mono (show {z | ∃ i : ℕ, i < d + 1 ∧ t ^ i = z} ⊆
        {z | ∃ i : ℕ, i < d + 1 + 1 ∧ t ^ i = z} from by
          rintro _ ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩)) hw
    rw [map_add, map_mul, map_mul, map_pow, ← chart, mul_pow, e, Algebra.smul_def]
    ring

/-- A form of exact order d has a unit leading coefficient after discarding
terms divisible by the exceptional parameter. -/
theorem initial (gen : 𝔪 = Ideal.span {x, y}) (chart : φ x * t = φ y)
    {d : ℕ} {a : R} (ha : a ∈ 𝔪 ^ d) (exactOrder : a ∉ 𝔪 ^ (d + 1)) :
    ∃ j ≤ d, ∃ u : R, IsUnit u ∧ ∃ w ∈ Low R t j, ∃ z : B,
      φ a = φ x ^ d * (φ u * t ^ j + w + φ x * z) := by
  induction d generalizing a with
  | zero =>
    rw [pow_one] at exactOrder
    exact ⟨0, le_rfl, a, notMem_maximalIdeal.mp exactOrder, 0, Submodule.zero_mem _, 0, by simp⟩
  | succ d ih =>
    obtain ⟨b, hb, c, rfl⟩ := split_power gen d ha
    by_cases hc : c ∈ 𝔪
    · have hx : x ∈ 𝔪 := gen.symm ▸ Ideal.subset_span (by simp)
      have hy : y ∈ 𝔪 := gen.symm ▸ Ideal.subset_span (by simp)
      have nb : b ∉ 𝔪 ^ (d + 1) := by
        intro h
        apply exactOrder
        rw [pow_succ]
        exact Ideal.add_mem _ (mul_comm x b ▸ Ideal.mul_mem_mul h hx)
          (Ideal.mul_mem_mul (Ideal.pow_mem_pow hy _) hc)
      obtain ⟨j, hj, u, hu, w, hw, z, e⟩ := ih hb nb
      obtain ⟨v, -, ev⟩ := expand gen chart (d := 1) (by simpa using hc : c ∈ 𝔪 ^ 1)
      refine ⟨j, by omega, u, hu, w, hw, z + t ^ (d + 1) * v, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, ← chart, mul_pow, e, ev]
      ring
    obtain ⟨w, hw, e⟩ := expand gen chart hb
    refine ⟨d + 1, le_rfl, c, notMem_maximalIdeal.mp hc, w, hw, 0, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, ← chart, mul_pow, e]
    ring

end Surfaces.Eff.QuadraticTransform
