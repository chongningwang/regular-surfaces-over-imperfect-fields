/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Numerics.Horizontal
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # A weighted form of the blow-up argument in red, Lemma 2.19

Index curves by their original labels, retained under strict transform. A state tracks
only (-1)-curves. Their weights are fiber multiplicity times degree over the residue
field of the base point. The geometric blow-up formulas are inputs to this model.
-/

public section

namespace Surfaces.Red

variable {ι : Type*} [DecidableEq ι] {m deg : ι → ℕ}

/-- Nonempty sequences of blow-ups over one point, starting at an integral conic.
At the first blow-up, a simple rational center also leaves the transformed conic as
a (-1)-curve. At later steps untouched curves survive. Every curve through the center
contributes its multiplicity, and its constant field embeds in the center's field. -/
inductive FiberHistory (m deg : ι → ℕ) : Finset ι → Prop
  | first {s : Finset ι} (e : ι) (he : e ∈ s) (hm : 0 < m e) (hd : 0 < deg e)
      (simple : m e = 1 → deg e = 1 → ∃ t ∈ s, t ≠ e ∧ 0 < m t ∧ 0 < deg t) :
      FiberHistory m deg s
  | blow {s t : Finset ι} (previous : FiberHistory m deg s) (e : ι)
      (fresh : e ∉ s) (he : e ∈ t)
      (order : ∑ i ∈ s \ t, m i ≤ m e)
      (extension : ∀ i ∈ s \ t, deg i ≤ deg e) :
      FiberHistory m deg t

/-- The total weight is at least two, even if there is a unique (-1)-curve. -/
theorem FiberHistory.weight {s : Finset ι} (h : FiberHistory m deg s) :
    2 ≤ ∑ i ∈ s, m i * deg i := by
  induction h with
  | @first s e he hm hd simple =>
    have hle := Finset.single_le_sum (f := fun i ↦ m i * deg i)
      (fun _ _ ↦ Nat.zero_le _) he
    by_cases h : 2 ≤ m e * deg e
    · exact h.trans hle
    have hm' := Nat.mul_le_mul_left (m e) hd
    have hd' := Nat.mul_le_mul_right (deg e) hm
    obtain ⟨t, ht, hne, hmt, hdt⟩ := simple (by omega) (by omega)
    have ht' := Finset.single_le_sum (f := fun i ↦ m i * deg i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, ht⟩)
    rw [← Finset.add_sum_erase _ _ he]
    have := Nat.mul_pos hmt hdt
    have := Nat.mul_pos hm hd
    omega
  | @blow s t _ e fresh he order extension ih =>
    have removed : ∑ i ∈ s \ t, m i * deg i ≤ m e * deg e := calc
      _ ≤ ∑ i ∈ s \ t, m i * deg e :=
        Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _ (extension i hi)
      _ = (∑ i ∈ s \ t, m i) * deg e := (Finset.sum_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ order
    have kept : s ∩ t ⊆ t.erase e := by
      intro i hi
      obtain ⟨his, hit⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_erase.mpr ⟨fun h ↦ fresh (h ▸ his), hit⟩
    rw [← Finset.sum_sdiff (Finset.inter_subset_left : s ∩ t ⊆ s),
      Finset.sdiff_inter_self_left] at ih
    rw [← Finset.add_sum_erase _ _ he]
    exact ih.trans (Nat.add_le_add removed (Finset.sum_le_sum_of_subset kept))

/-- The alternatives of Lemma 2.19 for a unique curve. -/
theorem FiberHistory.unique {e : ι} (h : FiberHistory m deg {e}) :
    2 ≤ m e ∨ (m e = 1 ∧ 1 < deg e) := by
  have hw := h.weight
  rw [Finset.sum_singleton] at hw
  by_cases hm : 2 ≤ m e
  · exact Or.inl hm
  have hpos : 0 < m e := Nat.pos_of_mul_pos_right (by omega : 0 < m e * deg e)
  rw [show m e = 1 by omega, one_mul] at hw
  omega

end Surfaces.Red
