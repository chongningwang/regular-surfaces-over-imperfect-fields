/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.ExceptionalCurves.ExceptionalPullback

/-! # Negative definiteness on each exceptional component -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Exceptional

open RegularSurface

universe u

variable {k : Type u} [Field k] {X Z : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {σ : X ⟶ Z}

/-- A zero coefficient forces every adjacent coefficient to vanish. A strictly
negative row therefore forces positivity on the entire connected component. -/
theorem positive_of_connected {ι : Type u} [Fintype ι] {A : ι → ι → ℚ}
    (symm : ∀ i j, A i j = A j i) (off : ∀ i j, i ≠ j → 0 ≤ A i j)
    (o : ι) (conn : ∀ i, Relation.ReflTransGen (fun a b ↦ 0 < A a b) o i)
    {c : ι → ℚ} (nn : ∀ i, 0 ≤ c i) (low : ∀ i, (∑ j, A i j * c j) ≤ 0)
    (strict : (∑ j, A o j * c j) < 0) (i : ι) : 0 < c i := by
  have term (a : ι) (zero : c a = 0) (b : ι) : 0 ≤ A a b * c b := by
    by_cases eq : a = b
    · rw [← eq, zero, mul_zero]
    exact mul_nonneg (off a b eq) (nn b)
  induction conn i with
  | refl =>
    exact lt_of_le_of_ne (nn o) fun e ↦ strict.not_ge
      (Finset.sum_nonneg fun j _ ↦ term o e.symm j)
  | @tail a b path edge ih =>
    refine lt_of_le_of_ne (nn b) fun e ↦ ?_
    have le : A b a * c a ≤ ∑ j, A b j * c j :=
      Finset.single_le_sum (f := fun j ↦ A b j * c j)
        (fun j _ ↦ term b e.symm j) (Finset.mem_univ a)
    rw [symm b a] at le
    exact (mul_pos edge ih).not_ge (le.trans (low b))

theorem Cycle.diagonal_negative {ι : Type u} [Fintype ι] {A : ι → ι → ℚ}
    (C : Cycle A) (i : ι) : A i i < 0 := by
  classical
  let x (j : ι) : ℚ := if j = i then 1 else 0
  have ne : x ≠ 0 := fun e ↦ by simpa [x] using congrFun e i
  simpa [x] using C.negative x ne

variable [IsModification σ] (t : Vertex σ)

/-- Restrict the effective exceptional part of a Cartier pullback to the
component through t. Orthogonality removes all terms in other components. -/
theorem cycle_of_divisor {E : SchemeWeilDivisor X} (supp : Supported σ E) (eff : 0 ≤ E)
    (low : ∀ i : Vertex σ, row h i.val E ≤ 0) (strict : row h t.val E < 0) :
    Nonempty (Cycle (matrix h t)) := by
  let c (i : Component h t) : ℚ := E (curve h t i)
  have eq (i : Component h t) :
      (∑ j, matrix h t i j * c j) = (row h (curve h t i) E : ℚ) := by
    unfold matrix c
    exact_mod_cast (row_eq_sum h t supp i).symm
  have symm (i j) : matrix h t i j = matrix h t j i := by
    unfold matrix
    rw [h.entry_comm]
  have off (i j) (ne : i ≠ j) : 0 ≤ matrix h t i j := by
    unfold matrix
    exact_mod_cast (h.entry_facts ((curve h t).injective.ne ne)).2
  have nn (i) : 0 ≤ c i := by
    unfold c
    exact_mod_cast (show 0 ≤ E (curve h t i) from eff _)
  have le (i) : (∑ j, matrix h t i j * c j) ≤ 0 := by
    rw [eq]
    exact_mod_cast low i.val
  have lt : (∑ j, matrix h t (root h t) j * c j) < 0 := by
    rw [eq]
    exact_mod_cast strict
  exact ⟨⟨root h t, c, positive_of_connected symm off _ (connected h t) nn le lt,
    symm, off, connected h t, le, lt⟩⟩

variable [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
  {l : Type u} [Field l] (q : Z ⟶ Spec (.of l)) [LocallyOfFiniteType q]
  (cart : CartierMultiples Z)

include q cart

theorem component_cycle : Nonempty (Cycle (matrix h t)) := by
  have := h.integral
  obtain ⟨E, supp, eff, low, strict⟩ := cycle_divisor h q cart t
  exact cycle_of_divisor h t supp eff low strict

theorem negative_definite (x : Component h t → ℚ) (ne : x ≠ 0) :
    (∑ i, x i * ∑ j, matrix h t i j * x j) < 0 := by
  obtain ⟨C⟩ := component_cycle h t q cart
  exact C.negative x ne

theorem self_negative : h.entry t.val t.val < 0 := by
  obtain ⟨C⟩ := component_cycle h t q cart
  have eq := C.diagonal_negative (root h t)
  unfold matrix at eq
  exact_mod_cast eq

theorem part_negative {G : SchemeWeilDivisor X} (supp : Supported σ G)
    (mem : t.val ∈ G.support) : h.pairing (part h t G) G < 0 := by
  let x (i : Component h t) : ℚ := G (curve h t i)
  have ne : x ≠ 0 := by
    intro eq
    have zero : (G t.val : ℚ) = 0 := congrFun eq (root h t)
    exact Finsupp.mem_support_iff.mp mem (by exact_mod_cast zero)
  have neg := negative_definite h t q cart x ne
  unfold matrix x at neg
  rw [pairing_part]
  simp only [row_eq_sum h t supp]
  exact_mod_cast neg

/-- Every nonzero signed exceptional divisor has strictly negative square,
even if its support meets several connected components. -/
theorem square_negative (G : SchemeWeilDivisor X) (supp : Supported σ G)
    (ne : G ≠ 0) : h.pairing G G < 0 := by
  induction G using (measure fun D : SchemeWeilDivisor X ↦ D.support.card).wf.induction with
  | h G ih =>
    obtain ⟨i, mem⟩ := Finsupp.support_nonempty_iff.mpr ne
    let t : Vertex σ := ⟨i, supp i mem⟩
    let R := G - part h t G
    have sub : R.support ⊂ G.support := by
      refine ⟨fun _ hj ↦ (rest_mem h t hj).1, fun le ↦ ?_⟩
      exact (rest_mem h t (le mem)).2 ⟨root h t, rfl⟩
    have low : h.pairing R R ≤ 0 := by
      by_cases z : R = 0
      · simp [z]
      exact (ih R (Finset.card_lt_card sub) (fun j hj ↦ supp j (sub.1 hj)) z).le
    have orth : h.pairing (part h t G) R = 0 := by
      rw [pairing_part]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [orthogonal h t supp j, mul_zero]
    have eq : h.pairing G G = h.pairing (part h t G) G + h.pairing R R := by
      rw [← sub_eq_iff_eq_add', ← LinearMap.sub_apply, ← map_sub]
      change h.pairing R G = h.pairing R (G - part h t G)
      rw [map_sub (h.pairing R), h.pairing_comm R (part h t G), orth, sub_zero]
    rw [eq]
    exact add_neg_of_neg_of_nonpos (part_negative h t q cart supp mem) low

end Surfaces.Red.Exceptional
