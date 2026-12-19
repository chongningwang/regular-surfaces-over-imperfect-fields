/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Numerics.Horizontal
public import Mathlib.Data.Fintype.BigOperators

/-! # Connectedness of anticanonical supports, red §2 and §4

Vertices are components of the support, edges are incidences. Start on the Mori
model where each vertical component meets the horizontal one. At a blow-up an edge
can disappear only between components through the center. The new exceptional curve
belongs to the support if its coefficient is positive.
-/

public section

namespace Surfaces.Red

universe u

/-- Incidence changes in a sequence of blow-ups. For each center, w records the
coefficient-weighted intersections of strict transforms with the exceptional curve.
The equation for their sum is adjunction on that curve. -/
inductive SupportHistory : {α : Type u} → (α → α → Prop) → Prop
  | star {α : Type u} {R : α → α → Prop} (center : α)
      (meets : ∀ i, i = center ∨ R center i) : SupportHistory R
  | blow {α β : Type u} [Fintype α] {R : α → α → Prop} {S : β → β → Prop}
      (previous : SupportHistory R) (strict : α → β) (μ : ℕ) (w : α → ℕ)
      (adj : ∑ i, w i = μ + 1)
      (edges : ∀ i j, R i j → S (strict i) (strict j) ∨ (0 < w i ∧ 0 < w j))
      (absent : μ = 0 → Function.Surjective strict)
      (present : 0 < μ → ∃ e, (∀ i, 0 < w i → S (strict i) e) ∧
        ∀ j, j = e ∨ ∃ i, strict i = j) :
      SupportHistory S

/-- A property constant along edges is constant on the support. This gives the
direction of Lemma 2.12 needed for Lemma 4.8. -/
theorem SupportHistory.constant {α : Type u} {R : α → α → Prop}
    (h : SupportHistory R) (P : α → Prop) (along : ∀ i j, R i j → (P i ↔ P j))
    (x y : α) : P x ↔ P y := by
  classical
  induction h with
  | star center meets =>
    have eq (i) : P center ↔ P i := by
      rcases meets i with rfl | hi
      · rfl
      · exact along _ _ hi
    exact (eq x).symm.trans (eq y)
  | @blow α β _ R S _ strict μ w adj edges absent present ih =>
    have old (i j : α) : P (strict i) ↔ P (strict j) := by
      apply ih (fun k ↦ P (strict k)) _ i j
      intro a b hab
      rcases edges a b hab with edge | ⟨ha, hb⟩
      · exact along _ _ edge
      by_cases hm : μ = 0
      · have he : b = a := by
          by_contra hne
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at adj
          have := Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩)
          omega
        rw [he]
      obtain ⟨e, inc, _⟩ := present (Nat.pos_of_ne_zero hm)
      exact (along _ _ (inc a ha)).trans (along _ _ (inc b hb)).symm
    by_cases hm : μ = 0
    · obtain ⟨i, rfl⟩ := absent hm x
      obtain ⟨j, rfl⟩ := absent hm y
      exact old i j
    obtain ⟨e, inc, cover⟩ := present (Nat.pos_of_ne_zero hm)
    have pos : 0 < ∑ i, w i := by omega
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp pos
    have eq (z) : P (strict i) ↔ P z := by
      rcases cover z with rfl | ⟨j, rfl⟩
      · exact along _ _ (inc i hi)
      · exact old i j
    exact (eq x).symm.trans (eq y)

/-- Lemma 4.8. A nonempty part with no incidences to its complement exhausts the
support. In the application this part is the general fiber and the curves over P. -/
theorem SupportHistory.exhausts {α : Type u} {R : α → α → Prop}
    (h : SupportHistory R) (main : α → Prop) (root : α) (hr : main root)
    (separated : ∀ i j, R i j → (main i ↔ main j)) : ∀ i, main i :=
  fun i ↦ (h.constant main separated root i).mp hr

end Surfaces.Red
