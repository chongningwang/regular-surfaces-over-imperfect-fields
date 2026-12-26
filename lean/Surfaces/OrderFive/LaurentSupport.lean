/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.AtlasCover

/-! # Laurent support detected by the residue pairing -/

open Red61 Red61.Fields Red61.Charts Red61.Fan Red61.Contraction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Red61.AffineGluing
open Red61.FrobeniusDescent

namespace Surfaces.Eff.OrderFive.Residue

noncomputable section

abbrev term (a : k) (v : Lattice) := includeK a * monomial v
abbrev dualExp (v : Lattice) := ((-1, -1) : Lattice) - v

theorem term_mem (a : k) (v : Lattice) : term a v ∈ torusRing :=
  torusRing.mul_mem (torusRing.algebraMap_mem _) (monomial_mem_torus _)

theorem top_sep (b : k) (h : ∀ a, top (a * b) = 0) : b = 0 := by
  by_contra ne
  specialize h (pMonomial (4, 4) / b)
  rw [div_mul_cancel₀ _ ne, ← pBasis_apply, top, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same] at h
  exact one_ne_zero h

def atExp (x : K) (v : Lattice) := coeff (monomial (dualExp v) * x)

theorem expansion {x : K} (hx : x ∈ torusRing) :
    ∃ u : Finset Lattice, ∀ t : Finset Lattice, u ⊆ t →
      ∑ v ∈ t, term (atExp x v) v = x := by
  refine torus_induction (P := fun x ↦ ∃ u : Finset Lattice, ∀ t : Finset Lattice, u ⊆ t →
    ∑ v ∈ t, term (atExp x v) v = x) ?_ ?_ hx
  · intro a w
    refine ⟨{w}, fun t ht ↦ ?_⟩
    have f (v : Lattice) : atExp (term a w) v = if w = v then a else 0 := by
      unfold atExp term
      rw [mul_left_comm, ← monomial_mul]
      change coeff (a • monomial _) = _
      simp only [map_smul, coeff_monomial, show dualExp v + w = (-1, -1) ↔ w = v by
        unfold dualExp; rw [sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]]
      split <;> simp
    rw [Finset.sum_eq_single_of_mem w (ht (by simp))]
    · rw [f, ite_eq_left rfl]
    · intro v _ ne
      rw [f, ite_eq_right (Ne.symm ne)]
      simp [term]
  · intro x y hx hy
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun u hu ↦ ?_⟩
    simp only [term, atExp, mul_add, map_add, add_mul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (hs u (Finset.union_subset_iff.mp hu).1)
      (ht u (Finset.union_subset_iff.mp hu).2)

def Miss (x : K) (v : Lattice) := ∀ a, res (term a (dualExp v) * x) = 0

theorem by_support {x : K} (hx : x ∈ torusRing) {P : K → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (good : ∀ a v, ¬Miss x v → P (term a v)) : P x := by
  obtain ⟨u, hu⟩ := expansion hx
  rw [← hu u le_rfl]
  apply Finset.sum_induction _ _ add zero
  intro v _
  by_cases h : Miss x v
  · have e : atExp x v = 0 := by
      apply top_sep
      intro a
      specialize h a
      rw [term, mul_assoc] at h
      change top (coeff (a • (monomial (dualExp v) * x))) = 0 at h
      rw [map_smul] at h
      exact h
    simpa [term, e] using zero
  exact good _ _ h

theorem sep {x : K} (hx : x ∈ torusRing)
    (h : ∀ z ∈ torusRing, res (z * x) = 0) : x = 0 :=
  by_support (P := fun x ↦ x = 0) hx rfl (by simp_all) fun _ v hv ↦
    (hv fun a ↦ h _ (term_mem a (dualExp v))).elim

end
end Surfaces.Eff.OrderFive.Residue
