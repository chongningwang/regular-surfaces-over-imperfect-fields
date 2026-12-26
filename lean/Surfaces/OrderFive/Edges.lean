/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.Residue

/-! # The four boundary rays -/

open Red61 Red61.Fields Red61.Charts Red61.Fan Red61.Contraction

namespace Surfaces.Eff.OrderFive.Residue

noncomputable section

def value (r v : Lattice) := r.1 * v.1 + r.2 * v.2
def half (r : Lattice) := support (fun v ↦ 0 ≤ value r v)

theorem inside (r v : Lattice) (h : 0 ≤ value r v) : monomial v ∈ half r :=
  Algebra.subset_adjoin ⟨v, h, rfl⟩

theorem avoid (r d : Lattice) (a : k) (h : value r (-1, -1) < value r d)
    {x : K} (hx : x ∈ half r) : res (includeK a * monomial d * x) = 0 := by
  refine induction (u := fun v ↦ 0 ≤ value r v) (P := fun z ↦
    res (includeK a * monomial d * z) = 0) (by simp [value]) ?_ ?_ ?_ hx
  · intro v w hv hw
    simp only [value, Prod.fst_add, Prod.snd_add, mul_add] at *
    linarith
  · intro b v hv
    have ne : d + v ≠ (-1, -1) := by
      intro e
      rw [← e] at h
      simp only [value, Prod.fst_add, Prod.snd_add, mul_add] at *
      linarith
    rw [mul_mul_mul_comm, ← map_mul, ← monomial_mul, res_term, ite_eq_right ne]
  · intro b c hb hc
    rw [mul_add, map_add, hb, hc, add_zero]

theorem chart_half (r : Lattice) (i : Fin 6)
    (a : 0 ≤ value r (first i)) (b : 0 ≤ value r (second i)) : chartRing i ≤ half r := by
  apply Algebra.adjoin_le
  rintro z (h|h)
  · exact h ▸ inside r _ a
  · rw [Set.mem_singleton_iff] at h
    exact h ▸ inside r _ b

abbrev pair (i j : Fin 4) := Red61.Contraction.ring i ⊔ Red61.Contraction.ring j

theorem all_torus (i : Fin 4) : Red61.Contraction.ring i ≤ torusRing := by
  fin_cases i
  · exact chart_le_torus 0
  · exact chart_le_torus 3
  · exact chart_le_torus 5
  · exact (coneRing_le_iff _).mpr fun _ ↦ monomial_mem_torus _

theorem diag02 : pair 0 2 = torusRing :=
  nonAdjacent_pair_eq_torus 0 5 (by decide)

theorem diag13 : pair 1 3 = torusRing := by
  refine le_antisymm (sup_le (all_torus _) (all_torus _)) ?_
  let E := pair 1 3
  have b (i : Fin 4) : monomial (coneExponent i) ∈ E :=
    (show coneRing ≤ E from le_sup_right) (cone_generator_mem i)
  have c : chartRing 3 ≤ E := le_sup_left
  apply torus_le_of_coordinates 3 E (c (y₁_mem 3)) (c (y₂_mem 3))
  · have z : (y₁ 3)⁻¹ = monomial (coneExponent 3 + second 3 + second 3) := by
      rw [show coneExponent 3 + second 3 + second 3 = (1, 0) by decide]
      simp [y₁, first, monomial]
    rw [z, monomial_mul, monomial_mul]
    exact E.mul_mem (E.mul_mem (b 3) (c (y₂_mem 3))) (c (y₂_mem 3))
  · have z : (y₂ 3)⁻¹ = monomial (coneExponent 2) := by
      simp [y₂, second, monomial, coneExponent, zpow_neg, mul_comm]
    exact z.symm ▸ b 2

def edgeRes : L →+ ell where
  toFun x := res (c₁^4 * (x : K))
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]

theorem positive (r : Lattice) (h : value r (-1, -1) < 0) {x : L}
    (hx : (x : K) ∈ half r) : edgeRes x = 0 := by
  have e := avoid r 0 (c 0 ^ 4) (by simpa [value] using h) hx
  rw [map_pow, includeK_c, show monomial 0 = 1 by simp [monomial], mul_one] at e
  exact e

theorem negative (r : Lattice) (h : value r (-1, -1) < value r (4, -4)) {x : L}
    (ht : (x : K) ∈ torusRing) (hx : (x : K) ∈ half r) : edgeRes x = 0 := by
  have e := avoid r (4, -4) 1 h hx
  rw [map_one, one_mul, show ((4, -4) : Lattice) = (4 : ℤ) • ((1, -1) : Lattice) by decide,
    monomial_zsmul, show (4 : ℤ) = ↑(4 : ℕ) by decide, zpow_natCast] at e
  exact (change_slice ht x.property).trans e

def Side (i j : Fin 4) : Prop := ∀ x : L, (x : K) ∈ pair i j → edgeRes x = 0

theorem side01 : Side 0 1 := by
  intro x hx
  apply positive (0, 1) (by decide)
  exact (show pair 0 1 ≤ half (0, 1) from sup_le (chart_half _ 0 (by decide) (by decide))
    (chart_half _ 3 (by decide) (by decide))) hx

theorem side03 : Side 0 3 := by
  intro x hx
  apply positive (1, 0) (by decide)
  exact (show pair 0 3 ≤ half (1, 0) from sup_le (chart_half _ 0 (by decide) (by decide))
    ((coneRing_le_iff _).mpr fun i ↦ inside _ _ (by fin_cases i <;> decide))) hx

theorem side12 : Side 1 2 := by
  intro x hx
  apply negative (-1, -2) (by decide) ((sup_le (all_torus 1) (all_torus 2)) hx)
  exact (show pair 1 2 ≤ half (-1, -2) from sup_le (chart_half _ 3 (by decide) (by decide))
    (chart_half _ 5 (by decide) (by decide))) hx

theorem side23 : Side 2 3 := by
  intro x hx
  apply negative (-2, -5) (by decide) ((sup_le (all_torus 2) (all_torus 3)) hx)
  exact (show pair 2 3 ≤ half (-2, -5) from sup_le (chart_half _ 5 (by decide) (by decide))
    ((coneRing_le_iff _).mpr fun i ↦ inside _ _ (by fin_cases i <;> decide))) hx

end
end Surfaces.Eff.OrderFive.Residue
