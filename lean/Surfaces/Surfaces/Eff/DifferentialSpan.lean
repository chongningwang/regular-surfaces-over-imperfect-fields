/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveWitness

/-! # Separating an inseparable relation by differentiation

Use an annihilating row of minimal support. Dividing by one nonzero
coordinate makes the differentiated row have strictly smaller support.
This avoids any finite-rank hypothesis on the absolute differentials
of the constant field.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {p : ℕ} {ι : Type*} [Fintype ι]

/-- Independence over the p-th powers in the ground field. -/
@[expose] def PowerIndependent (p : ℕ) (a : ι → k) : Prop :=
  ∀ c : ι → k, ∑ i, c i ^ p * a i = 0 → ∀ i, c i = 0

theorem annihilator_row (V : Submodule k (ι → k)) (lt : V < ⊤) :
    ∃ w : ι → k, w ≠ 0 ∧ ∀ v ∈ V, ∑ i, v i * w i = 0 := by
  obtain ⟨f, nz, ker⟩ := V.exists_le_ker_of_lt_top lt
  let b := Pi.basisFun k ι
  have val (v) : ∑ i, v i * f (b i) = f v := by
    have e := congrArg f (b.sum_repr v)
    simpa only [map_sum, map_smul, smul_eq_mul, b, Pi.basisFun_repr] using e
  refine ⟨fun i ↦ f (b i), ?_, fun v hv ↦ (val v).trans (ker hv)⟩
  intro eq
  apply nz
  apply LinearMap.ext
  intro v
  rw [← val]
  exact Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ (congrFun eq i)

theorem differential_span {V : Submodule k (ι → k)} (lt : V < ⊤) (hp : 0 < p)
    {a : ι → k} (ind : PowerIndependent p a) (mem : a ∈ V) :
    ∃ x : k, (∀ b, x ≠ b ^ p) ∧ ∀ d : Derivation ℤ k k, d x ≠ 0 →
      ∃ v ∈ V, (fun i ↦ d (v i)) ∉ V := by
  classical
  let support (w : ι → k) := Finset.univ.filter (fun i ↦ w i ≠ 0)
  have iff (w) (i) : i ∈ support w ↔ w i ≠ 0 := by simp [support]
  obtain ⟨w, ne, ker⟩ := annihilator_row V lt
  let good (t : ι → k) := t ≠ 0 ∧ ∀ v ∈ V, ∑ i, v i * t i = 0
  have ex : ∃ n : ℕ, ∃ w, good w ∧ (support w).card = n := ⟨_, w, ⟨ne, ker⟩, rfl⟩
  obtain ⟨w, ⟨ne, ker⟩, eq⟩ := Nat.find_spec ex
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := Function.ne_iff.mp ne
  let u := fun i ↦ w i / w j
  have unit : u j = 1 := div_self hj
  have orth (v) (hv : v ∈ V) : ∑ i, v i * u i = 0 := by
    simp only [u, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, ker v hv, zero_mul]
  obtain ⟨l, bad⟩ : ∃ l, ∀ b : k, u l ≠ b ^ p := by
    by_contra! all
    choose c e using all
    have z := orth a mem
    simp only [e, mul_comm (a _)] at z
    have zero := ind c z j
    have h := e j
    rw [unit, zero] at h
    rw [zero_pow hp.ne'] at h
    exact one_ne_zero h
  refine ⟨u l, bad, fun d nz ↦ ?_⟩
  by_cases stable : ∀ v ∈ V, (fun i ↦ d (v i)) ∈ V
  · have small : support (fun i ↦ d (u i)) ⊂ support w := by
      refine ⟨fun i hi ↦ (iff w i).mpr (fun z ↦ (iff _ _).mp hi ?_), fun sub ↦ ?_⟩
      · simp [u, z]
      exact (iff _ j).mp (sub ((iff w j).mpr hj)) (by rw [unit, Derivation.map_one_eq_zero])
    have ker' (v) (hv : v ∈ V) : ∑ i, v i * d (u i) = 0 := by
      have e := congrArg d (orth v hv)
      simp only [map_sum, map_zero, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib,
        mul_comm (u _) (d _)] at e
      exact (add_eq_zero_iff_eq_neg.mp e).trans (by rw [orth _ (stable v hv), neg_zero])
    have less := (Finset.card_lt_card small).trans_eq eq
    exact (Nat.find_min ex less ⟨_, ⟨fun z ↦ nz (congrFun z l), ker'⟩, rfl⟩).elim
  exact not_forall.mp stable |>.imp fun _ h ↦ not_imp.mp h

end Surfaces.Eff
