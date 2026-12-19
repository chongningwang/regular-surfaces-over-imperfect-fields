/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Fiber

/-! # Negative definiteness and signs of exceptional pullback coefficients -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u v

namespace Exceptional

variable {ι : Type v} [Fintype ι]

/-- A connected symmetric intersection matrix with a positive cycle meeting
every component nonpositively and at least one strictly negatively. -/
structure Cycle (A : ι → ι → ℚ) where
  root : ι
  c : ι → ℚ
  pos : ∀ i, 0 < c i
  symm : ∀ i j, A i j = A j i
  off : ∀ i j, i ≠ j → 0 ≤ A i j
  connected : ∀ i, Relation.ReflTransGen (fun i j ↦ 0 < A i j) root i
  low : ∀ i, (∑ j, A i j * c j) ≤ 0
  strict : (∑ j, A root j * c j) < 0

namespace Cycle

variable {A : ι → ι → ℚ} (C : Cycle A)

include C

/-- Writing x_i = c_i r_i expresses the negative square as a sum of
weighted squares of differences, plus the intersections of the cycle. -/
theorem energy (r : ι → ℚ) :
    (∑ i, ∑ j, A i j * C.c i * C.c j * (r i - r j) ^ 2) =
      2 * (∑ i, C.c i * (r i) ^ 2 * ∑ j, A i j * C.c j) -
      2 * (∑ i, C.c i * r i * ∑ j, A i j * (C.c j * r j)) := by
  let t (i j : ι) := C.c i * (r i) ^ 2 * (A i j * C.c j)
  have swap : (∑ i, ∑ j, t j i) = ∑ i, ∑ j, t i j := Finset.sum_comm
  have eq (i j : ι) : A i j * C.c i * C.c j * (r i - r j) ^ 2 =
      t i j + t j i - 2 * (C.c i * r i * (A i j * (C.c j * r j))) := by
    unfold t
    rw [C.symm j i]
    ring
  simp_rw [eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [swap, ← two_mul]
  simp only [t, Finset.mul_sum]

theorem negative (x : ι → ℚ) (nz : x ≠ 0) :
    (∑ i, x i * ∑ j, A i j * x j) < 0 := by
  let r (i) := x i / C.c i
  have hx (i) : C.c i * r i = x i := mul_div_cancel₀ _ (C.pos i).ne'
  have term (i j) : 0 ≤ A i j * C.c i * C.c j * (r i - r j) ^ 2 := by
    by_cases e : i = j
    · simp [e]
    exact mul_nonneg (mul_nonneg (mul_nonneg (C.off i j e) (C.pos i).le) (C.pos j).le)
      (sq_nonneg _)
  have low (i) : C.c i * r i ^ 2 * (∑ j, A i j * C.c j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (C.pos i).le (sq_nonneg _)) (C.low i)
  have id := C.energy r
  simp_rw [hx] at id
  have left := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
    Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ term i j
  have right := Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ low i
  by_contra! nonneg
  have zero := le_antisymm (show (∑ i, ∑ j, A i j * C.c i * C.c j * (r i - r j) ^ 2) ≤ 0
    by linarith) left
  have flat (i j) : A i j * C.c i * C.c j * (r i - r j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ term i j)).mp
      ((Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ term i j)).mp zero i (Finset.mem_univ _))
      j (Finset.mem_univ _)
  have root : r C.root = 0 := by
    by_contra ne
    have neg := Finset.sum_neg' (s := Finset.univ) (fun i _ ↦ low i)
      ⟨C.root, Finset.mem_univ _, mul_neg_of_pos_of_neg
        (mul_pos (C.pos _) (sq_pos_of_ne_zero ne)) C.strict⟩
    linarith
  apply nz
  funext i
  have h : r i = 0 := by
    induction C.connected i with
    | refl => exact root
    | @tail i j _ e ih =>
      have a := mul_pos (mul_pos e (C.pos i)) (C.pos j)
      have eq := (mul_eq_zero.mp (flat i j)).resolve_left a.ne'
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp eq)).symm.trans ih
  rw [← hx, h, mul_zero]
  rfl

/-- A cycle with nonpositive intersection against each exceptional prime
has nonnegative coefficients. -/
theorem nonnegative (x : ι → ℚ) (h : ∀ i, (∑ j, A i j * x j) ≤ 0) (i : ι) : 0 ≤ x i := by
  let y (i) := min (x i) 0
  have nn (j) : 0 ≤ y j * ∑ l, A j l * y l := by
    by_cases hj : x j < 0
    · apply mul_nonneg_of_nonpos_of_nonpos (min_le_right _ _)
      refine le_trans (Finset.sum_le_sum fun l _ ↦ ?_) (h j)
      by_cases e : j = l
      · subst l
        simp [y, hj.le]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (C.off _ _ e)
    simp [y, le_of_not_gt hj]
  have eq : y = 0 := by
    by_contra ne
    exact (C.negative y ne).not_ge (Finset.sum_nonneg fun j _ ↦ nn j)
  exact (min_eq_right_iff.mp (congrFun eq i))

end Cycle
end Exceptional

namespace RegularSurface

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  {h : RegularSurface k Y} {K : SchemeWeilDivisor Y}

/-- On a regular surface, a negative curve of negative canonical degree
has genus zero and square minus its constant-field degree. -/
theorem negative_exception (S : h.SerreTheory K) (t : CodimensionOnePoint Y)
    (neg : h.entry t t < 0) (bad : row h t K < 0) :
    curveGenus k t = 0 ∧ h.entry t t = -weight k t ∧ row h t K = -weight k t := by
  have dv := row_dvd h t (Finsupp.single t 1)
  rw [row, h.pairing_single, one_mul, one_mul] at dv
  have := Int.le_of_dvd (neg_pos.mpr neg) (dvd_neg.mpr dv)
  have := Int.le_of_dvd (neg_pos.mpr bad) (dvd_neg.mpr (row_dvd h t K))
  have := S.adjunction t
  omega

theorem minimal_degree (S : h.SerreTheory K) (t : CodimensionOnePoint Y)
    (neg : h.entry t t < 0) (minimal : ¬ (curveGenus k t = 0 ∧ h.entry t t = -weight k t)) :
    0 ≤ row h t K := by
  by_contra! bad
  obtain ⟨a, b, _⟩ := negative_exception S t neg bad
  exact minimal ⟨a, b⟩

end RegularSurface

namespace Resolution

open RegularSurface

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  {ι : Type v} [Fintype ι] [DecidableEq ι] {p : ℕ} {h : RegularSurface k Y}
  {Z : Scheme.{u}} {σ : Y ⟶ Z} {multiple : SchemeWeilDivisor Z → LineBundleClass Z}
  (R : Resolution h p ι σ multiple)

abbrev matrix (i j : ι) : ℚ := h.entry (R.e i) (R.e j)

/-- The strict transform of the chosen fiber supplies the required cycle. -/
def cycle (hp : 5 ≤ p) : Exceptional.Cycle R.matrix := by
  have eq (i) : (∑ j, R.matrix i j * (R.c j : ℚ)) =
      -(p : ℚ) * (row h (R.e i) R.F : ℚ) := by
    have e := R.orthogonalF i
    rw [map_add, map_nsmul, nsmul_eq_mul, R.row_sum] at e
    have z : (∑ j, (R.c j : ℤ) * h.entry (R.e i) (R.e j)) =
        -(p : ℤ) * row h (R.e i) R.F := by rw [neg_mul]; omega
    simp only [matrix, mul_comm (Int.cast _ : ℚ) (_ : ℚ)]
    exact_mod_cast z
  refine ⟨R.o, fun i ↦ R.c i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact_mod_cast (R.data (by omega)).positive hp i
  · intro i j
    exact_mod_cast h.entry_comm (R.e i) (R.e j)
  · intro i j ne
    unfold matrix
    exact_mod_cast (h.entry_facts (R.e.injective.ne ne)).2
  · intro i
    induction R.connected i with
    | refl => exact .refl
    | @tail i j _ step ih =>
      apply Relation.ReflTransGen.tail ih
      unfold matrix
      exact_mod_cast (h.entry_incidence (R.e.injective.ne step.1)).2.2.mpr step.2
  · intro i
    rw [eq, R.sectionF]
    split <;> simp [neg_mul, mul_nonneg]
  · rw [eq, R.sectionF, ite_eq_left rfl, neg_mul, neg_neg_iff_pos]
    have b : 0 < R.b := by have := R.odd; omega
    positivity

theorem negative_definite (hp : 5 ≤ p) (x : ι → ℚ) (nz : x ≠ 0) :
    (∑ i, x i * ∑ j, R.matrix i j * x j) < 0 := (R.cycle hp).negative x nz

theorem unique_coefficients (hp : 5 ≤ p) {x y : ι → ℚ}
    (eq : ∀ i, (∑ j, R.matrix i j * x j) = ∑ j, R.matrix i j * y j) : x = y := by
  by_contra ne
  have neg := R.negative_definite hp (x - y) (sub_ne_zero.mpr ne)
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, eq, sub_self, mul_zero,
    Finset.sum_const_zero, lt_self_iff_false] at neg

theorem discrepancy_nonneg (hp : 5 ≤ p)
    (minimal : ∀ i, ¬ (curveGenus k (R.e i) = 0 ∧ h.entry (R.e i) (R.e i) = -weight k (R.e i)))
    (x : ι → ℚ) (eq : ∀ i, (∑ j, R.matrix i j * x j) = -(row h (R.e i) R.K : ℚ)) :
    ∀ i, 0 ≤ x i := by
  apply (R.cycle hp).nonnegative
  intro i
  rw [eq, neg_nonpos]
  exact_mod_cast minimal_degree R.serre _ (R.negative i) (minimal i)

end Resolution

end Surfaces.Red
