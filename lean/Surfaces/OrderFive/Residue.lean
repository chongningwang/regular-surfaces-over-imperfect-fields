/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.Laurent

/-! # Residues and the height-one foliation -/

open Red61 Red61.Fields Red61.Charts Red61.Fan Red61.Contraction

namespace Surfaces.Eff.OrderFive.Residue

noncomputable section

def support (u : Lattice → Prop) : Subalgebra k K :=
  Algebra.adjoin k (monomial '' {v | u v})

theorem induction {u : Lattice → Prop} (zero : u 0)
    (plus : ∀ v w, u v → u w → u (v + w)) {P : K → Prop}
    (term : ∀ (a : k) v, u v → P (includeK a * monomial v))
    (add : ∀ x y, P x → P y → P (x + y)) {x : K} (hx : x ∈ support u) : P x := by
  change x ∈ (Algebra.adjoin k _).toSubmodule at hx
  rw [Algebra.adjoin_eq_span] at hx
  suffices ∀ a : k, P (includeK a * x) by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    have h : ∃ v, u v ∧ monomial v = x := by
      induction hx using Submonoid.closure_induction with
      | mem x h => exact h
      | one => exact ⟨0, zero, by simp [monomial]⟩
      | mul x y _ _ h g =>
        obtain ⟨v, hv, rfl⟩ := h
        obtain ⟨w, hw, rfl⟩ := g
        exact ⟨_, plus v w hv hw, monomial_mul v w⟩
    obtain ⟨v, hv, rfl⟩ := h
    exact fun a ↦ term a v hv
  | zero => intro a; simpa using term 0 0 zero
  | add x y _ _ h g => intro a; rw [mul_add]; exact add _ _ (h a) (g a)
  | smul r x _ h =>
    intro a
    change P (includeK a * (includeK r * x))
    rw [← mul_assoc, ← map_mul]
    exact h _

theorem torus_induction {P : K → Prop} (term : ∀ (a : k) v, P (includeK a * monomial v))
    (add : ∀ x y, P x → P y → P (x + y)) {x : K} (hx : x ∈ torusRing) : P x := by
  apply induction (u := fun _ ↦ True) trivial (fun _ _ _ _ ↦ trivial)
    (fun a v _ ↦ term a v) add
  simpa [support, torusRing] using hx

/-- Coefficient of c₁⁴ c₂⁴ t⁻¹ w⁻¹ over the fifth-power field. -/
def res : K →+ ell := top.toAddMonoidHom.comp coeff.toAddMonoidHom

theorem res_term (a : k) (v : Lattice) :
    res (includeK a * monomial v) = if v = (-1, -1) then top a else 0 := by
  change top (coeff (a • monomial v)) = _
  rw [map_smul, coeff_monomial]
  split <;> simp

theorem delta_term (a : k) (v : Lattice) :
    delta (includeK a * monomial v) =
      includeK (coeffDeriv 0 a) * monomial v +
      includeK (coeffDeriv 1 a) * monomial ((1, 0) + v) +
      includeK (a * v.1) * monomial (v + (-1, 1)) := by
  rw [Derivation.leibniz, delta_on_k, derivative_monomial, monomial_mul (1, 0),
    map_mul, map_intCast, smul_eq_mul, smul_eq_mul, show monomial (1, 0) = t by simp [monomial]]
  ring

theorem delta_mem {x : K} (hx : x ∈ torusRing) : delta x ∈ torusRing := by
  have term (a : k) (v : Lattice) : includeK a * monomial v ∈ torusRing :=
    torusRing.mul_mem (torusRing.algebraMap_mem a) (monomial_mem_torus _)
  refine torus_induction (P := fun z ↦ delta z ∈ torusRing) ?_ ?_ hx
  · intro a v
    rw [delta_term]
    exact torusRing.add_mem (torusRing.add_mem (term _ _) (term _ _)) (term _ _)
  · intro a b ha hb
    rw [map_add]
    exact torusRing.add_mem ha hb

theorem res_delta {x : K} (hx : x ∈ torusRing) : res (delta x) = 0 := by
  refine torus_induction (P := fun z ↦ res (delta z) = 0) ?_ ?_ hx
  · intro a v
    rw [delta_term, map_add, map_add, res_term, res_term, res_term, top_partial, top_partial]
    simp only [ite_self, zero_add]
    split
    · next h =>
      have hv : v.1 = 0 := by
        have e : v.1 + (-1) = -1 := congrArg Prod.fst h
        omega
      simp [hv]
    · rfl
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, add_zero]

def s : K := monomial (1, -1)

theorem ds : delta s = 1 := by
  rw [s, derivative_monomial, show ((1, -1) : Lattice) + (-1, 1) = 0 by decide]
  simp [monomial]

theorem c_mem (i : Fin 2) : coord (Fin.castLE (by decide) i) ∈ torusRing := by
  have h : includeK (c i) ∈ torusRing := torusRing.algebraMap_mem _
  rw [includeK_c] at h
  exact h

def primitive (a b : K) := a^4*b - 2*a^3*b^2 + 2*a^2*b^3 - a*b^4

/-- The two slices c₁ and t/w give the same functional on invariants. -/
theorem change_slice {x : K} (hx : x ∈ torusRing) (h : delta x = 0) :
    res (c₁^4*x) = res (s^4*x) := by
  have ha : c₁ ∈ torusRing := c_mem 0
  have hb : s ∈ torusRing := monomial_mem_torus _
  have two : (2 : K) ∈ torusRing := by simp
  have hf : primitive c₁ s ∈ torusRing := by
    unfold primitive
    exact torusRing.sub_mem (torusRing.add_mem (torusRing.sub_mem
      (torusRing.mul_mem (torusRing.pow_mem ha _) hb)
      (torusRing.mul_mem (torusRing.mul_mem two (torusRing.pow_mem ha _))
        (torusRing.pow_mem hb _)))
      (torusRing.mul_mem (torusRing.mul_mem two (torusRing.pow_mem ha _))
        (torusRing.pow_mem hb _))) (torusRing.mul_mem ha (torusRing.pow_mem hb _))
  have e : delta (primitive c₁ s * x) = c₁^4*x - s^4*x := by
    simp only [primitive, Derivation.leibniz, map_add, map_sub, Derivation.leibniz_pow,
      delta_c₁, ds, h, show delta 2 = 0 by simpa using delta.map_natCast 2,
      smul_eq_mul, nsmul_eq_mul]
    ring
  have z := res_delta (torusRing.mul_mem hf hx)
  rw [e, map_sub] at z
  exact sub_eq_zero.mp z

def seed : K := includeK (pMonomial (4, 4)) * monomial (-1, -1)

/-- The fourth derivative is invariant because the fifth derivative vanishes. -/
def witness : L :=
  ⟨delta (delta (delta (delta seed))), delta_five _⟩

theorem seed_mem : seed ∈ torusRing :=
  torusRing.mul_mem (torusRing.algebraMap_mem _) (monomial_mem_torus _)

theorem witness_mem : (witness : K) ∈ torusRing :=
  delta_mem (delta_mem (delta_mem (delta_mem seed_mem)))

theorem move (n : ℕ) {x : K} (hx : x ∈ torusRing) :
    res (c₁^(n+1)*delta x) = -((n+1) • res (c₁^n*x)) := by
  have h := res_delta (torusRing.mul_mem (torusRing.pow_mem (show c₁ ∈ torusRing from c_mem 0)
    (n+1)) hx)
  rw [Derivation.leibniz, Derivation.leibniz_pow, delta_c₁, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, mul_one, Nat.add_sub_cancel, mul_smul_comm, mul_comm x, map_add, map_nsmul] at h
  exact eq_neg_of_add_eq_zero_left h

theorem witness_res : res (c₁^4 * (witness : K)) ≠ 0 := by
  have e : res seed = 1 := by
    rw [seed, res_term, ite_eq_left rfl, ← pBasis_apply, top, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  change res (c₁^4 * delta (delta (delta (delta seed)))) ≠ 0
  rw [move 3 (delta_mem (delta_mem (delta_mem seed_mem))), move 2 (delta_mem (delta_mem seed_mem)),
    move 1 (delta_mem seed_mem), move 0 seed_mem, pow_zero, one_mul, e]
  norm_num [nsmul_eq_mul]
  change (24 : ell) ≠ 0
  have h : (5 : ell) = 0 := CharP.cast_eq_zero ell 5
  intro e
  apply one_ne_zero (α := ell)
  linear_combination 5*h - e

end
end Surfaces.Eff.OrderFive.Residue
