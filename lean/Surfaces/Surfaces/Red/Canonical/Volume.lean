/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Ideal.Operations

/-! # The top product in the infinitesimal diagonal of a height-one map -/

public section
noncomputable section

namespace Surfaces.Red.Canonical

open Matrix

variable {L R ι : Type*} [Field L] [CommRing R] [Algebra L R] [Fintype ι]
  {p : ℕ}

@[expose] def volume (p : ℕ) (x : ι → R) : R := ∏ i, x i ^ (p - 1)

private theorem shear {a b z : R} (h : b * z = 0) (n : ℕ) :
    (a + b) ^ n * z = a ^ n * z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc, ih, add_mul, mul_left_comm b, h, mul_zero, add_zero,
      mul_assoc]

/-- The top monomial transforms by the (p−1)-st power of the determinant. -/
theorem volume_linear [DecidableEq ι] [ExpChar R p] (M : Matrix ι ι L) (x : ι → R)
    (nil : ∀ i, x i ^ p = 0) :
    volume p (M.map (algebraMap L R) *ᵥ x) = algebraMap L R (M.det ^ (p - 1)) * volume p x := by
  induction M using Matrix.diagonal_transvection_induction generalizing x with
  | hdiag d _ =>
    simp [volume, Matrix.diagonal_apply, Matrix.mulVec, dotProduct, apply_ite (algebraMap L R),
      ite_mul, Finset.prod_mul_distrib, Finset.prod_pow, mul_pow]
  | htransvec t =>
    rw [t.det, one_pow, map_one, one_mul]
    let y := t.toMatrix.map (algebraMap L R) *ᵥ x
    have eq (i) : y i = x i + if i = t.i then algebraMap L R t.c * x t.j else 0 := by
      by_cases hi : i = t.i <;>
        simp [hi, eq_comm (a := t.i), y, Matrix.TransvectionStruct.toMatrix,
        Matrix.transvection, Matrix.mulVec,
        dotProduct, Matrix.single, Matrix.one_apply, ite_and, add_mul, Finset.sum_add_distrib,
        ite_mul, apply_ite (algebraMap L R)]
    let S := Finset.univ.erase t.i
    have same : ∏ i ∈ S, y i ^ (p - 1) = ∏ i ∈ S, x i ^ (p - 1) := by
      exact Finset.prod_congr rfl fun i hi ↦ by simp [eq, (Finset.mem_erase.mp hi).1]
    change volume p y = _
    unfold volume
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t.i),
      ← Finset.mul_prod_erase _ (fun i ↦ x i ^ (p - 1)) (Finset.mem_univ t.i),
      same, eq, ite_eq_left rfl]
    apply shear
    rw [mul_assoc, ← Finset.mul_prod_erase S _ (Finset.mem_erase.mpr
      ⟨t.hij.symm, Finset.mem_univ t.j⟩), ← mul_assoc (x t.j), ← pow_succ',
      Nat.sub_add_cancel (expChar_pos R p), nil, zero_mul, mul_zero]
  | hmul A B ha hb =>
    have nil' (i) : (B.map (algebraMap L R) *ᵥ x) i ^ p = 0 := by
      simp [Matrix.mulVec, dotProduct, sum_pow_char, mul_pow, nil]
    rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      ← mulVec_mulVec, ha _ nil', hb _ nil, det_mul, mul_pow, map_mul, mul_assoc]

private theorem vanishes (x : ι → R) (hp : 0 < p) (nil : ∀ i, x i ^ p = 0) :
    Ideal.span (Set.range x) ^ (Fintype.card ι * (p - 1) + 1) = ⊥ := by
  classical
  suffices ∀ s : Finset ι, Ideal.span (x '' (s : Set ι)) ^ (s.card * (p - 1) + 1) = ⊥ by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    let J := Ideal.span (x '' (s : Set ι))
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, Finset.card_insert_of_notMem hi,
      Nat.add_mul, one_mul, add_assoc, Nat.sub_add_cancel hp, ← Ideal.add_eq_sup, add_pow]
    rw [Ideal.sum_eq_sup]
    apply bot_unique
    apply Finset.sup_le
    intro j hj
    by_cases h : p ≤ j
    · have e : Ideal.span ({x i} : Set R) ^ j = ⊥ := by
        rw [Ideal.span_singleton_pow, pow_eq_zero_of_le h (nil i), Ideal.span_singleton_eq_bot]
      rw [e, Ideal.bot_mul, Ideal.bot_mul]
    · have e : J ^ (s.card * (p - 1) + p - j) = ⊥ :=
        bot_unique ((Ideal.pow_le_pow_right (by omega)).trans ih.le)
      rw [e, Ideal.mul_bot, Ideal.bot_mul]

private theorem product_error {I : Ideal R} {a b c d : R} {n m : ℕ}
    (ha : a ∈ I ^ n) (hd : d ∈ I ^ m)
    (hab : a - b ∈ I ^ (n + 1)) (hcd : c - d ∈ I ^ (m + 1)) :
    a * c - b * d ∈ I ^ (n + m + 1) := by
  rw [show a * c - b * d = a * (c - d) + (a - b) * d by ring]
  apply Ideal.add_mem
  · rw [add_assoc, pow_add]
    exact Ideal.mul_mem_mul ha hcd
  · rw [add_right_comm, pow_add]
    exact Ideal.mul_mem_mul hab hd

private theorem power_error {I : Ideal R} {x y : R}
    (hx : x ∈ I) (hy : y ∈ I) (e : x - y ∈ I ^ 2) (n : ℕ) :
    x ^ n - y ^ n ∈ I ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x, pow_succ y]
    exact product_error (I := I) (n := n) (m := 1) (Ideal.pow_mem_pow hx n)
      (by rwa [pow_one] : y ∈ I ^ 1) ih e

theorem volume_congr (x y : ι → R) (hp : 0 < p) (nil : ∀ i, x i ^ p = 0)
    (I : Ideal R) (gen : Ideal.span (Set.range x) = I)
    (hy : ∀ i, y i ∈ I) (z : ι → R) (hz : ∀ i, z i ∈ I) (err : ∀ i, y i - z i ∈ I ^ 2) :
    volume p y = volume p z := by
  classical
  have pair (s : Finset ι) (w : ι → R) (hw : ∀ i, w i ∈ I) :
      ∏ i ∈ s, w i ^ (p - 1) ∈ I ^ (s.card * (p - 1)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul,
        add_comm, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hw i) _) ih
  have aux (s : Finset ι) :
      (∏ i ∈ s, y i ^ (p - 1)) - (∏ i ∈ s, z i ^ (p - 1)) ∈ I ^ (s.card * (p - 1) + 1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
        Nat.add_mul, one_mul, add_comm (s.card * _)]
      exact product_error (I := I) (n := p - 1) (m := s.card * (p - 1))
        (Ideal.pow_mem_pow (hy i) _) (pair s z hz)
        (power_error (hy i) (hz i) (err i) _) ih
  have h := aux Finset.univ
  rw [← gen, Finset.card_univ, vanishes x hp nil, Ideal.mem_bot, sub_eq_zero] at h
  exact h

/-- Only the linear part of a change of infinitesimal coordinates affects the top product. -/
theorem volume_change [DecidableEq ι] [ExpChar R p] (x y : ι → R) (I : Ideal R)
    (gen : Ideal.span (Set.range x) = I) (nil : ∀ i, x i ^ p = 0)
    (hy : ∀ i, y i ∈ I) (M : Matrix ι ι L)
    (lin : ∀ i, y i - (M.map (algebraMap L R) *ᵥ x) i ∈ I ^ 2) :
    volume p y = algebraMap L R (M.det ^ (p - 1)) * volume p x := by
  rw [← volume_linear M x nil]
  refine volume_congr x y (expChar_pos R p) nil I gen hy _ (fun i ↦ ?_) lin
  exact I.sum_mem fun j _ ↦ I.mul_mem_left _ (gen ▸ Ideal.subset_span (Set.mem_range_self j))

end Surfaces.Red.Canonical
