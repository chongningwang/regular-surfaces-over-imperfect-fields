/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.LocalDerivation
public import TauCeti.RingTheory.Derivation.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # The truncated Taylor section of Theorem 8.3 -/

public section
noncomputable section

namespace Surfaces.Geonormal.Taylor

open Finset

variable {K R A : Type*} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
  {p : ℕ} (D : Derivation K R R) (f : R →ₐ[K] A) (u : A)

/-- Taylor coefficients evaluated after a change of rings. -/
def term (x : R) (n : ℕ) : A :=
  u ^ n * f (D^[n] x) * algebraMap K A (n.factorial : K)⁻¹

variable [CharP K p] (hp : p.Prime)

include hp in
private theorem factorialUnit {n : ℕ} (lt : n < p) : (n.factorial : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p, hp.dvd_factorial]
  exact lt.not_ge

include hp in
private theorem coefficient (i j : ℕ) (lt : i + j < p) :
    (((i + j).factorial : K)⁻¹ * ((i + j).choose i : K)) =
    (i.factorial : K)⁻¹ * (j.factorial : K)⁻¹ := by
  have a := factorialUnit (K := K) hp (show i < p by omega)
  have b := factorialUnit (K := K) hp (show j < p by omega)
  have c := factorialUnit (K := K) hp lt
  have h := Nat.add_choose_mul_factorial_mul_factorial i j
  rw [← Nat.choose_symm_add] at h
  have eq : ((i + j).choose i : K) * i.factorial * j.factorial = (i + j).factorial := by
    simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → K) h
  field_simp
  linear_combination eq

include hp in
private theorem productTerm (x y : R) (n : ℕ) (lt : n < p) :
    term D f u (x * y) n = ∑ ij ∈ antidiagonal n, term D f u x ij.1 * term D f u y ij.2 := by
  rw [term, D.iterate_apply_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl ?_
  rintro ⟨i, j⟩ hij
  obtain rfl : i + j = n := mem_antidiagonal.mp hij
  simp only [term, map_natCast, nsmul_eq_mul, map_mul, pow_add]
  have eq := congrArg (algebraMap K A) (coefficient (K := K) hp i j lt)
  rw [map_mul, map_natCast, map_mul] at eq
  linear_combination u ^ i * u ^ j * f (D^[i] x) * f (D^[j] y) * eq

include hp in
theorem sum_mul (nil : u ^ p = 0) (x y : R) :
    ∑ n ∈ range p, term D f u (x * y) n =
      (∑ i ∈ range p, term D f u x i) * ∑ j ∈ range p, term D f u y j := by
  let S := range p ×ˢ range p
  let total (z : ℕ × ℕ) := z.1 + z.2
  let F (z : ℕ × ℕ) := term D f u x z.1 * term D f u y z.2
  rw [sum_mul_sum, ← sum_product (range p) (range p) F]
  calc
    _ = ∑ n ∈ range p, ∑ z ∈ S with total z = n, F z := by
      refine sum_congr rfl fun n hn ↦ ?_
      have lt := mem_range.mp hn
      have e : antidiagonal n = S.filter (fun z ↦ total z = n) := by
        ext z
        simp only [S, total, mem_antidiagonal, mem_filter, mem_product, mem_range]
        omega
      rw [productTerm D f u hp x y n lt, e]
    _ = _ := by
      rw [sum_fiberwise_eq_sum_filter]
      apply sum_subset (filter_subset _ _)
      intro z hz out
      have le : p ≤ z.1 + z.2 := by
        simpa [mem_filter, hz, total] using out
      have zero : u ^ z.1 * u ^ z.2 = 0 := by
        rw [← pow_add, pow_eq_zero_of_le le nil]
      unfold F term
      linear_combination f (D^[z.1] x) * f (D^[z.2] y) *
        algebraMap K A (z.1.factorial : K)⁻¹ * algebraMap K A (z.2.factorial : K)⁻¹ * zero

private theorem higher (x : R) (hx : D x = 0) (n : ℕ) : D^[n+1] x = 0 := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

omit [CharP K p] in
include hp in
private theorem constant (a : K) :
    ∑ n ∈ range p, term D f u (algebraMap K R a) n = algebraMap K A a := by
  rw [sum_eq_single 0]
  · simp [term]
  · rintro (_ | n) _ hn
    · contradiction
    simp [term, higher D _ (D.map_algebraMap a) n]
  · simp [hp.pos]

/-- Truncated Taylor evaluation at any element killed by its p-th power. -/
def eval (nil : u ^ p = 0) : R →ₐ[K] A where
  toFun x := ∑ n ∈ range p, term D f u x n
  map_one' := by simpa using constant D f u hp 1
  map_zero' := by simpa using constant D f u hp 0
  map_add' x y := by
    have add (n : ℕ) : D^[n] (x + y) = D^[n] x + D^[n] y := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
    simp only [term, add, map_add, mul_add, add_mul, sum_add_distrib]
  map_mul' := sum_mul D f u hp nil
  commutes' := constant D f u hp

theorem eval_parameter (nil : u ^ p = 0) {t : R} (hit : D t = 1) :
    eval D f u hp nil t = f t + u := by
  change ∑ n ∈ range p, term D f u t n = _
  rw [← sum_subset (range_mono hp.two_le)]
  · simp [sum_range_succ, term, hit]
  · rintro (_ | _ | n) _ out
    · simp at out
    · simp at out
    rw [term, Function.iterate_succ_apply, hit, higher D 1 (by simp) n]
    simp

variable {t : R}

omit [CharP K p] in
include hp in
theorem below (t : R) : Ideal.span {t ^ p} ≤ Ideal.span {t} :=
  Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self _ hp.ne_zero)

omit [CharP K p] in
private theorem nilpotent (t : R) :
    (-Ideal.Quotient.mkₐ K (Ideal.span {t ^ p}) t) ^ p = 0 := by
  rw [neg_pow, ← map_pow]
  exact mul_eq_zero_of_right _ (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))

/-- The Taylor substitution descends since it sends the parameter to zero. -/
def split (hit : D t = 1) : R ⧸ Ideal.span {t} →ₐ[K] R ⧸ Ideal.span {t ^ p} :=
  Ideal.Quotient.liftₐ _ (eval D _ _ hp (nilpotent (K := K) t)) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, eval_parameter D _ _ hp _ hit, add_neg_cancel, zero_mul])

theorem reduce_split (hit : D t = 1) (x : R ⧸ Ideal.span {t}) :
    Ideal.Quotient.factorₐ K (below hp t) (split D hp hit x) = x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  let q := Ideal.Quotient.mkₐ K (Ideal.span {t ^ p})
  let red := Ideal.Quotient.factorₐ K (below hp t)
  have kill : red (q t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  change red (∑ n ∈ range p, term D q (-q t) a n) = _
  rw [map_sum, sum_eq_single 0]
  · simp only [term, pow_zero, one_mul, Function.iterate_zero_apply, Nat.factorial_zero,
      Nat.cast_one, inv_one, map_one, mul_one]
    rfl
  · intro n _ hn
    rw [term, map_mul, map_mul, map_pow, map_neg, kill, neg_zero, zero_pow hn, zero_mul, zero_mul]
  · simp [hp.pos]

open IsLocalRing

theorem nonzero_cotangent [IsLocalRing R] (hit : D t = 1) :
    t ∉ maximalIdeal R ^ 2 := by
  rw [sq]
  intro ht
  have h : D t ∈ maximalIdeal R := by
    refine Submodule.mul_induction_on ht ?_ ?_
    · intro a ha b hb
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb)
    · intro a b ha hb
      rw [map_add]
      exact Ideal.add_mem _ ha hb
  rw [hit] at h
  exact (mem_maximalIdeal 1).mp h isUnit_one

include hp in
/-- Choose representatives of the section simultaneously. Every polynomial
relation modulo t on the original tuple holds modulo t^p on these lifts. -/
theorem lift_relations (hit : D t = 1) {ι : Type*} (x : ι → R) :
    ∃ y : ι → R, (∀ i, y i - x i ∈ Ideal.span {t}) ∧
      ∀ F : MvPolynomial ι K, MvPolynomial.aeval x F ∈ Ideal.span {t} →
        MvPolynomial.aeval y F ∈ Ideal.span {t ^ p} := by
  let q := Ideal.Quotient.mkₐ K (Ideal.span {t})
  let Q := Ideal.Quotient.mkₐ K (Ideal.span {t ^ p})
  let σ := split D hp hit
  choose y hy using fun i ↦ Ideal.Quotient.mk_surjective (σ (q (x i)))
  have lifts (i : ι) : Q (y i) = σ (q (x i)) := hy i
  refine ⟨y, fun i ↦ ?_, fun F hF ↦ ?_⟩
  · apply Ideal.Quotient.eq.mp
    change Ideal.Quotient.factorₐ K (below hp t) (Q (y i)) = q (x i)
    rw [lifts]
    exact reduce_split D hp hit _
  · have comm : Q.comp (MvPolynomial.aeval y) = σ.comp (q.comp (MvPolynomial.aeval x)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, lifts]
    have zero : q (MvPolynomial.aeval x F) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hF
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Q.comp (MvPolynomial.aeval y) F = 0
    rw [comm, AlgHom.comp_apply, AlgHom.comp_apply, zero, map_zero]

end Surfaces.Geonormal.Taylor

namespace Surfaces.Geonormal

open IsLocalRing Taylor

/-- Reduce the local estimate used in Corollary 8.5 to the remaining
genus bound for a parameter equipped with a section. -/
def LocalEstimate.ofSection {K R : Type*} [Field K] [CommRing R] [IsLocalRing R]
    [Algebra K R] {p g : ℕ} [CharP K p] (hp : p.Prime)
    (residue : ∀ x : R, ∃ a : K, x - algebraMap K R a ∈ maximalIdeal R)
    (π : KaehlerDifferential K R →ₗ[R] R) (surj : Function.Surjective π)
    (lower : ∀ t : R, t ∈ maximalIdeal R → t ∉ maximalIdeal R ^ 2 →
      ∀ σ : R ⧸ Ideal.span {t} →ₐ[K] R ⧸ Ideal.span {t ^ p},
        Function.RightInverse σ (Ideal.Quotient.factorₐ K (below hp t)) → p / 6 ≤ g) :
    LocalEstimate K R p g where
  algebra := inferInstance
  residue := residue
  projection := π
  surjective := surj
  lower D t ht hit := lower t ht (nonzero_cotangent D hit) (Taylor.split D hp hit)
    (reduce_split D hp hit)

end Surfaces.Geonormal
