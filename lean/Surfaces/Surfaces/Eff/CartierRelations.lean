/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.Ring

/-! # Relations between generators of a Cartier ideal -/

public section

namespace Surfaces.Eff

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- In a domain, relations with coefficients in I J among generators of
a principal ideal I are sums of pairwise relations with coefficients in J. -/
theorem cartier_relations [IsDomain R] (I J : Ideal R) (pr : I.IsPrincipal)
    (x : ι → R) (gen : Ideal.span (Set.range x) = I)
    (a : ι → R) (mem : ∀ i, a i ∈ I * J) (rel : ∑ i, a i * x i = 0) :
    ∃ b : ι → ι → R, (∀ i j, b i j ∈ J) ∧
      ∀ i, ∑ j, (b i j - b j i) * x j = a i := by
  obtain ⟨s, eq⟩ := pr.principal
  change I = Ideal.span {s} at eq
  have div : ∀ i, ∃ d ∈ J, s * d = a i := by
    intro i
    apply Ideal.mem_span_singleton_mul.mp
    rw [← eq]
    exact mem i
  choose d hd ha using div
  by_cases zero : s = 0
  · exact ⟨fun _ _ ↦ 0, fun _ _ ↦ J.zero_mem, fun i ↦ by simp [← ha i, zero]⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show s ∈ Ideal.span (Set.range x) by rw [gen, eq]; exact Ideal.subset_span (by simp))
  have rd : ∑ j, d j * x j = 0 := by
    apply mul_left_cancel₀ zero
    rw [Finset.mul_sum, mul_zero]
    simp only [← mul_assoc, ha, rel]
  refine ⟨fun i j ↦ d i * c j, fun i j ↦ J.mul_mem_right _ (hd i), fun i ↦ ?_⟩
  calc
    _ = ∑ j, (d i * (c j * x j) - c i * (d j * x j)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = a i := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc,
        rd, mul_zero, sub_zero, mul_comm, ha]

/-- Once multiplication by the generators is surjective from degree one
onwards, the filtration of sections equals the ordinary power filtration. -/
theorem section_ideals_eq_powers (I : Ideal R) (x : ι → R)
    (gen : Ideal.span (Set.range x) = I) (F : ℕ → Ideal R)
    (one : F 1 = I) (lower : ∀ n, I ^ n ≤ F n)
    (lift : ∀ n a, a ∈ F (n + 2) →
      ∃ b : ι → R, (∀ i, b i ∈ F (n + 1)) ∧ ∑ i, b i * x i = a) (n : ℕ) :
    F n = I ^ n := by
  induction n with
  | zero => exact le_antisymm (by simp) (lower 0)
  | succ n ih =>
    cases n with
    | zero => simpa using one
    | succ n =>
      refine le_antisymm (fun a ha ↦ ?_) (lower _)
      obtain ⟨b, hb, rfl⟩ := lift n a ha
      rw [pow_succ]
      apply Submodule.sum_mem
      intro i _
      exact Ideal.mul_mem_mul (ih ▸ hb i : b i ∈ I ^ (n + 1))
        (gen ▸ Ideal.subset_span (Set.mem_range_self i))

end Surfaces.Eff
