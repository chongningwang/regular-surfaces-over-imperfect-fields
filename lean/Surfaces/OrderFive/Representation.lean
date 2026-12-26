/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.InvariantBounds

/-! # Finite support and representation of torus functionals -/

open Red61 Red61.Fields Red61.Charts Red61.Fan Red61.Contraction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Red61.AffineGluing
open Red61.FrobeniusDescent

namespace Surfaces.Eff.OrderFive.Residue

noncomputable section

abbrev Tm (a : k) (v : Lattice) : torusRing := ⟨term a v, term_mem a v⟩

def Bounded (F : torusRing →+ ell) (i : Fin 4) :=
  ∃ b : ℤ, ∀ a v, b ≤ wt i v → F (Tm a v) = 0

theorem finite_box {F : torusRing →+ ell} (h : ∀ i, Bounded F i) :
    ∃ t : Finset Lattice, ∀ a v, v ∉ t → F (Tm a v) = 0 := by
  obtain ⟨p, hp⟩ := h 0
  obtain ⟨q, hq⟩ := h 1
  obtain ⟨r, hr⟩ := h 2
  refine ⟨Finset.Icc (-r - 2 * q, (-r - p) / 2) (p, q), fun a v e ↦ ?_⟩
  by_cases u : p ≤ wt 0 v
  · exact hp a v u
  by_cases w : q ≤ wt 1 v
  · exact hq a v w
  apply hr
  simp only [Finset.mem_Icc] at e
  change ¬((_ ≤ v.1 ∧ _ ≤ v.2) ∧ v.1 ≤ p ∧ v.2 ≤ q) at e
  norm_num [wt, value, ray] at u w ⊢
  omega

theorem top_repr (f : Module.Dual ell k) : ∃ b : k, ∀ a, top (a * b) = f a := by
  let g : k →ₗ[ell] Module.Dual ell k :=
    (LinearMap.llcomp ell k k ell top).comp (LinearMap.mul ell k).flip
  have : Module.Finite ell k := Module.Finite.of_basis pBasis
  have inj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun b h ↦ top_sep b fun a ↦ DFunLike.congr_fun h a
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ell) (V := k)).symm).mp inj f
  exact ⟨b, fun a ↦ DFunLike.congr_fun hb a⟩

theorem represent (F : torusRing →+ ell) (h : ∀ i, Bounded F i)
    (linear : ∀ (c : ell) a v, F (Tm (c • a) v) = c * F (Tm a v)) :
    ∃ y ∈ torusRing, ∀ x : torusRing, res (x.val * y) = F x := by
  classical
  have aux (v : Lattice) : ∃ b : k, ∀ a, top (a * b) = F (Tm a v) := by
    apply top_repr (f := {
      toFun := fun a ↦ F (Tm a v)
      map_add' := fun a b ↦ by
        rw [← map_add]
        congr 1
        exact Subtype.ext (by simp [Tm, term, add_mul])
      map_smul' := fun c a ↦ linear c a v })
  choose b hb using aux
  obtain ⟨t, ht⟩ := finite_box h
  let y := ∑ v ∈ t, term (b v) (dualExp v)
  refine ⟨y, torusRing.sum_mem (fun _ _ ↦ term_mem _ _), ?_⟩
  have eq (a : k) (w : Lattice) : res (term a w * y) = F (Tm a w) := by
    have mul (v : Lattice) : res (term a w * term (b v) (dualExp v)) =
        if w = v then F (Tm a v) else 0 := by
      rw [term, term, mul_mul_mul_comm, ← map_mul, ← monomial_mul, res_term, hb]
      simp only [show w + dualExp v = (-1, -1) ↔ w = v by
        unfold dualExp; rw [add_comm, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]]
    simp only [y, Finset.mul_sum, map_sum, mul, Finset.sum_ite_eq]
    split
    · rfl
    · exact (ht _ _ (by assumption)).symm
  rintro ⟨x, hx⟩
  refine torus_induction (P := fun z ↦ ∃ hz : z ∈ torusRing, res (z * y) = F ⟨z, hz⟩)
    (fun a v ↦ ⟨term_mem a v, eq a v⟩) ?_ hx |>.choose_spec
  rintro z w ⟨hz, ez⟩ ⟨hw, ew⟩
  refine ⟨torusRing.add_mem hz hw, ?_⟩
  rw [add_mul, map_add, ez, ew, ← map_add]
  rfl

theorem invariant_of_repr {F : torusRing →+ ell}
    (killD : ∀ x : torusRing, F ⟨delta x.val, delta_mem x.property⟩ = 0)
    {y : K} (hy : y ∈ torusRing) (e : ∀ x : torusRing, res (x.val * y) = F x) :
    delta y = 0 := by
  apply sep (delta_mem hy)
  intro x hx
  have eq := res_delta (torusRing.mul_mem hx hy)
  have z := (e ⟨_, delta_mem hx⟩).trans (killD ⟨_, hx⟩)
  change res (delta x * y) = 0 at z
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, mul_comm y, z, add_zero] at eq
  exact eq

theorem regular_of_repr {F : torusRing →+ ell} {y : K} (hy : y ∈ torusRing)
    (dy : delta y = 0) (e : ∀ x : torusRing, res (x.val * y) = F x)
    (i : Fin 4) (h : ∀ j, j = i ∨ j = i + 1 → ∀ a v, 4 * loss j ≤ wt j v →
      F (Tm a v) = 0) : y ∈ Red61.Contraction.ring i := by
  have bound (j : Fin 4) (hj : j = i ∨ j = i + 1) (v : Lattice) (hv : ¬Miss y v) :
      wt j (dualExp v) < 4 * loss j :=
    lt_of_not_ge fun bad ↦ hv fun a ↦ (e (Tm a _)).trans (h j hj a _ bad)
  have pos (j : Fin 4) (hj : j = i ∨ j = i + 1) (v : Lattice) (hv : ¬Miss y v) :
      0 ≤ wt j v := by
    have b := bound j hj v hv
    by_cases eq : j = 3
    · subst j
      apply improve hy dy _ v hv
      intro w hw
      have c := bound 3 hj w hw
      norm_num [wt, value, ray, dualExp, loss] at c ⊢
      omega
    fin_cases j <;> first
    | exact (eq rfl).elim
    | norm_num [wt, value, ray, dualExp, loss] at b ⊢; omega
  let E := Red61.Contraction.ring i
  exact by_support (P := fun x ↦ x ∈ E) hy E.zero_mem (fun _ _ ↦ E.add_mem) fun a v hv ↦
    E.mul_mem (E.algebraMap_mem a) (chart_mem i v (pos _ (.inl rfl) v hv)
      (pos _ (.inr rfl) v hv))

end
end Surfaces.Eff.OrderFive.Residue
