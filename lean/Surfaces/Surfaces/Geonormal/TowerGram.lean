/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.FibreBlocks

/-! # The unimodular tower lattice and its change of basis -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff Matrix
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {R : RuledModel A.regular}
  {t : PointSequence A B} {S P : SchemeWeilDivisor B.X}
  {n m : ℕ}

/-- Expand a determinant along a leading column with a single unit. -/
private theorem leadingUnit (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (i : Fin (n + 1)) (h : ∀ j, M j 0 = if j = i then 1 else 0) :
    M.det.natAbs = (M.submatrix i.succAbove Fin.succ).det.natAbs := by
  rw [det_succ_column_zero, Finset.sum_eq_single i]
  · simp [h, Int.natAbs_mul, Int.natAbs_pow]
  · intro j _ ne
    simp [h, ne]
  · simp

namespace FibreChange
variable (b : FibreChange R n)

/-- The original basis starts with F and A, followed by the total transforms. -/
@[expose] def basis : Fin (n + 2) → SchemeWeilDivisor A.X :=
  Fin.cons R.F (Fin.cons R.A b.L)

@[expose] def vectors : Fin (n + 2) → SchemeWeilDivisor A.X :=
  Fin.cons R.F (Fin.cons R.A (fun i ↦ primeDiv (b.E i)))

@[expose] def U := Matrix.of fun i j ↦ A.regular.pairing (b.basis i) (b.basis j)

@[expose] def change : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons 1 (fun _ ↦ 0)) (Fin.cons
    (Fin.cons 0 (Fin.cons 1 (fun _ ↦ 0))) (fun i ↦ Fin.cons (b.c i) (Fin.cons 0 (b.M i)))))

theorem index : b.change.det.natAbs = b.M.det.natAbs := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp only [change, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    one_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp only [submatrix_apply, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
    pow_zero, one_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  rfl

theorem rows (i : Fin (n + 2)) (D : SchemeWeilDivisor A.X) :
    A.regular.pairing (b.vectors i) D =
      ∑ j, b.change i j * A.regular.pairing (b.basis j) D := by
  cases i using Fin.cases with
  | zero => simp [Fin.sum_univ_succ, change, basis, vectors]
  | succ i =>
    cases i using Fin.cases with
    | zero => simp [Fin.sum_univ_succ, change, basis, vectors]
    | succ i =>
      simpa only [Fin.sum_univ_succ, change, basis, vectors, Matrix.of_apply, Fin.cons_zero,
        Fin.cons_succ, zero_mul, zero_add] using b.expansion i D

theorem gram : Matrix.of (fun i j ↦ A.regular.pairing (b.vectors i) (b.vectors j)) =
    b.change * b.U * b.changeᵀ := by
  ext i j
  rw [Matrix.of_apply, pairing_comm, rows, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [pairing_comm, rows, Matrix.transpose_apply, mul_comm (b.change j l), Matrix.mul_apply]
  rfl

private theorem change_ne (nz : b.M.det ≠ 0) : b.change.det ≠ 0 := by
  have := b.index
  omega

variable (p : R.Presentation) (ls : List.ofFn b.L = R.centres)

include p ls

/-- The section and fibre form a unimodular plane orthogonal to the negative
identity on the ordered total transforms. -/
theorem unimodular : b.U.det.natAbs = 1 := by
  have mem (i) : b.L i ∈ R.centres := by
    rw [← ls, List.mem_ofFn]
    exact ⟨i, rfl⟩
  have inj : Function.Injective b.L := List.nodup_ofFn.mp (ls.symm ▸ p.distinct)
  have sec : A.regular.pairing R.F R.A = 1 := (R.fibrePair p.fibre _).trans p.sectionDegree
  let j : Fin (n + 2) := Fin.succ 0
  let D := b.U.submatrix j.succAbove Fin.succ
  have first (i) : b.U i 0 = if i = j then 1 else 0 := by
    cases i using Fin.cases with
    | zero =>
      simp [U, basis, j, R.fibrePair p.fibre, p.fibreVertical]
    | succ i =>
      cases i using Fin.cases with
      | zero => simpa [U, basis, j] using (A.regular.pairing_comm R.A R.F).trans sec
      | succ i => simpa only [U, Matrix.of_apply, basis, Fin.cons_succ, Fin.cons_zero, j,
          Fin.succ_inj, Fin.succ_ne_zero, ite_false] using (p.vertical _ (mem i)).1
  have second (i) : D i 0 = if i = 0 then 1 else 0 := by
    cases i using Fin.cases with
    | zero => simpa [D, U, basis, j] using sec
    | succ i =>
      simpa [D, U, basis, j, Fin.succ_succAbove_succ] using (p.vertical _ (mem i)).2
  have diag : D.submatrix Fin.succ Fin.succ = -(1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext i l
    simp only [D, j, submatrix_apply, U, Matrix.of_apply, Fin.succ_succAbove_succ,
      Fin.succAbove_zero, basis, Fin.cons_succ, Matrix.neg_apply, Matrix.one_apply]
    split
    · next h => subst l; apply p.square _ (mem i)
    · next h => rw [neg_zero]; exact p.disjoint _ (mem i) _ (mem l) (inj.ne h)
  rw [leadingUnit _ j first, leadingUnit D 0 second, Fin.succAbove_zero, diag, det_neg]
  simp [Int.natAbs_pow]

private theorem coordinatesH :
    ∃ x : Fin (n + 2) → ℤ, ∀ D, A.regular.pairing R.H D =
      x ⬝ᵥ (fun j ↦ A.regular.pairing (b.basis j) D) := by
  obtain ⟨a, f, z, h⟩ := p.expansion
  refine ⟨Fin.cons f (Fin.cons a (fun i ↦ z (b.L i))), fun D ↦ ?_⟩
  rw [h, ← ls, List.map_ofFn, List.sum_ofFn, dotProduct, Fin.sum_univ_succ,
    Fin.sum_univ_succ, map_add, LinearMap.add_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply]
  simp only [basis, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, smul_eq_mul]
  ring

/-- The adjugate clears the denominator in the numerical expansion of H. -/
theorem span (nz : b.M.det ≠ 0) :
    ∃ (d : ℤ) (z : Fin (n + 2) → ℤ), d ≠ 0 ∧ ∀ D, A.regular.pairing D (d • R.H) =
      A.regular.pairing D (∑ i, z i • b.vectors i) := by
  obtain ⟨x, h⟩ := b.coordinatesH p ls
  have ne := b.change_ne nz
  refine ⟨b.change.det, x ᵥ* b.change.adjugate, ne, fun D ↦ ?_⟩
  let v := fun i ↦ A.regular.pairing (b.basis i) D
  have eq : (fun i ↦ A.regular.pairing (b.vectors i) D) = b.change *ᵥ v :=
    funext fun i ↦ b.rows i D
  rw [map_smul, pairing_comm, h, pairing_comm, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  change _ = (x ᵥ* b.change.adjugate) ⬝ᵥ (fun i ↦ A.regular.pairing (b.vectors i) D)
  rw [eq, dotProduct_mulVec, vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one,
    smul_dotProduct]
  rfl

theorem injective (nz : b.M.det ≠ 0) : Function.Injective b.vectors := by
  have ne := b.change_ne nz
  have u : b.U.det ≠ 0 := by
    intro e
    have := b.unimodular p ls
    simp [e] at this
  intro i j h
  by_contra bad
  have eq := det_zero_of_row_eq bad (M := Matrix.of (fun i j ↦
    A.regular.pairing (b.vectors i) (b.vectors j))) (by ext l; simp [h])
  rw [gram, det_mul, det_mul, det_transpose] at eq
  exact mul_ne_zero (mul_ne_zero ne u) ne eq

theorem vertical (i) : fiberDegree R.ruling.g (primeDiv (b.E i)) = 0 := by
  rw [← R.fibrePair p.fibre, pairing_comm]
  change row A.regular (b.E i) R.F = 0
  rw [b.expansion, R.fibrePair p.fibre, p.fibreVertical, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h : b.L j ∈ R.centres := by rw [← ls, List.mem_ofFn]; exact ⟨j, rfl⟩
  rw [(p.vertical _ h).1, mul_zero]

end FibreChange
end Surfaces.Geonormal.PointSequence
