/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.ReducibleFiber

/-! # Red, Lemmas 4.10–4.11 and Proposition 4.12 -/

public section

namespace Surfaces.Red

/-- Lemma 4.10. In the absence of a neighbor the pullback identity and adjunction
would force the odd degree b to equal the even canonical degree 2g - 2. -/
theorem neighbor {p n b g : ℕ} (hp : 0 < p) (odd : b % 2 = 1)
    (isolatedCut : n = p * b) (isolatedAdj : n + 2 = 2 * g + (p - 1) * b) :
    False := by
  have h : (p - 1) * b + b = p * b := by
    rw [← Nat.succ_mul, show (p - 1).succ = p by omega]
  omega

variable {ι : Type*}

/-- Data on a pushed-forward fiber in Case (2). The index set s omits contracted
components. Here r = [k(t):k], deg i = [k_T:k(t)] and I i = p (T̄ · F̄_b) over k.
The lower bound is the p-Cartier bound after clearing denominators. -/
structure FiberData (s : Finset ι) (r : ℕ) (m deg I : ι → ℕ) : Prop where
  base : 0 < r
  mult : ∀ i ∈ s, 0 < m i
  degree : ∀ i ∈ s, 0 < deg i
  total : ∑ i ∈ s, m i * I i = r
  lower : ∀ i ∈ s, 0 < I i → r * deg i ≤ I i

variable {s : Finset ι} {r : ℕ} {m deg I : ι → ℕ}

/-- Lemma 4.11, retaining equality of constant fields for Proposition 4.12. -/
theorem FiberData.unique (h : FiberData s r m deg I) {i : ι} (hi : i ∈ s) (hI : 0 < I i) :
    m i = 1 ∧ deg i = 1 ∧ ∀ j ∈ s, 0 < I j → j = i := by
  classical
  have eq := h.total
  rw [← Finset.add_sum_erase _ _ hi] at eq
  have hm := h.mult i hi
  have hd := h.degree i hi
  have hr := h.base
  have lo := h.lower i hi hI
  have h₁ := Nat.mul_le_mul_left r hd
  have h₂ := Nat.mul_le_mul_right (I i) hm
  have heq : I i = r := by omega
  have hmul : m i * I i = 1 * I i := by omega
  have hdeg : r * deg i = r * 1 := by omega
  refine ⟨Nat.eq_of_mul_eq_mul_right hI hmul, Nat.eq_of_mul_eq_mul_left hr hdeg, ?_⟩
  intro j hj hpos
  by_contra hne
  have := Finset.single_le_sum (f := fun k ↦ m k * I k)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, hj⟩)
  have := Nat.mul_pos (h.mult j hj) hpos
  omega

/-- Proposition 4.12. Every (-1)-curve survives on X and meets the pushed-forward
general fiber positively. Lemma 4.11 then forces a single (-1)-curve of weight one. -/
theorem FiberData.exclude [DecidableEq ι] (h : FiberData s r m deg I) {curves : Finset ι}
    (history : FiberHistory m deg curves)
    (survive : ∀ i ∈ curves, i ∈ s ∧ 0 < I i) : False := by
  obtain ⟨i, hi⟩ : curves.Nonempty := by
    by_contra! empty
    have hw := history.weight
    rw [empty, Finset.sum_empty] at hw
    omega
  obtain ⟨his, hp⟩ := survive i hi
  obtain ⟨hm, hd, uniq⟩ := h.unique his hp
  have single : curves = {i} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj ↦
      uniq j (survive j hj).1 (survive j hj).2⟩
  rw [single] at history
  have := history.unique
  omega

end Surfaces.Red
