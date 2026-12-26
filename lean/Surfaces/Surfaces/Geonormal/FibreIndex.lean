/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.HirzebruchTower

/-! # The index contributed by a reducible fibre in Proposition 7.5 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff Matrix
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {R : RuledModel A.regular}
  {t : PointSequence A B} {S P : SchemeWeilDivisor B.X}
  {n m : ℕ}

/-- Rows express the contracted components in terms of the fibre and total transforms. -/
structure FibreChange (R : RuledModel A.regular) (n : ℕ) where
  E : Fin n → CodimensionOnePoint A.X
  L : Fin n → SchemeWeilDivisor A.X
  M : Matrix (Fin n) (Fin n) ℤ
  c : Fin n → ℤ
  orth : ∀ i, row A.regular (E i) R.H = 0
  expansion : ∀ i D, row A.regular (E i) D = c i * A.regular.pairing R.F D +
    ∑ j, M i j * A.regular.pairing (L j) D

private theorem size {ι : Type*} [Fintype ι] (C : Matrix (Fin n) ι ℤ)
    (D : Matrix ι (Fin n) ℤ) (eq : C * D = 1) : n ≤ Fintype.card ι := by
  have inj : Function.Injective D.mulVecLin := by
    apply Function.LeftInverse.injective (g := C.mulVecLin)
    intro v
    change C *ᵥ D *ᵥ v = v
    rw [mulVec_mulVec, eq, one_mulVec]
  simpa using LinearMap.finrank_le_finrank_of_injective inj

/-- Replacing the full fibre by its surviving component changes the index
by the multiplicity at that component. -/
theorem cofactorIndex (C D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (eq : C * D = 1) :
    (D.submatrix Fin.succ Fin.succ).det.natAbs = (C 0 0).natAbs := by
  have unit : D.det.natAbs = 1 := by
    have h := congrArg (fun M ↦ M.det.natAbs) eq
    simp only [det_mul, Int.natAbs_mul, det_one, Int.natAbs_one] at h
    exact Nat.eq_one_of_dvd_one ⟨_, h.symm.trans (Nat.mul_comm _ _)⟩
  have adj : D.adjugate = D.det • C := by
    calc
      _ = C * D * D.adjugate := by rw [eq, one_mul]
      _ = _ := by rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have h := congrArg (fun M ↦ (M 0 0).natAbs) adj
  simpa only [adjugate_fin_succ_eq_det_submatrix, Fin.val_zero, zero_add, pow_zero,
    one_mul, Fin.succAbove_zero, Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, unit] using h

private theorem rows {ι : Type*} [Fintype ι] (T : Finset (CodimensionOnePoint A.X))
    (u : ι ≃ T) (V W : SchemeWeilDivisor A.X) (sub : V.support ⊆ T) :
    (∑ i, V (u i).val * row A.regular (u i).val W) = A.regular.pairing V W := by
  rw [expand_left, Finset.sum_subset sub (by
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, zero_mul]), Finset.sum_subtype T (fun _ ↦ Iff.rfl)]
  exact Fintype.sum_equiv u _ _ (fun _ ↦ rfl)

private theorem coordinates (T : Finset (CodimensionOnePoint A.X))
    (V W : Fin n → SchemeWeilDivisor A.X) (sub : ∀ i, (V i).support ⊆ T)
    (dual : ∀ i j, A.regular.pairing (V i) (W j) = if i = j then 1 else 0)
    {ι : Type*} [Fintype ι] (u : ι ≃ T) :
    (Matrix.of fun i j ↦ V i (u j).val) * (Matrix.of fun i j ↦ row A.regular (u i).val (W j)) =
      (1 : Matrix (Fin n) (Fin n) ℤ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← dual, ← rows T u _ _ (sub i)]
  rfl

private theorem enumerate (T : Finset (CodimensionOnePoint A.X))
    (V W : Fin (n + 1) → SchemeWeilDivisor A.X) (sub : ∀ i, (V i).support ⊆ T)
    (dual : ∀ i j, A.regular.pairing (V i) (W j) = if i = j then 1 else 0)
    (bound : T.card ≤ n + 1) (G : T) : ∃ u : Fin (n + 1) ≃ T, u 0 = G := by
  classical
  have low := size _ _ (coordinates T V W sub dual (Equiv.refl T))
  rw [Fintype.card_coe] at low
  let e := Finset.equivFinOfCardEq (le_antisymm bound low)
  exact ⟨(Equiv.swap 0 (e G)).trans e.symm, by simp⟩

private theorem invertRows (T : Finset (CodimensionOnePoint A.X))
    (V W : Fin n → SchemeWeilDivisor A.X) (sub : ∀ i, (V i).support ⊆ T)
    (dual : ∀ i j, A.regular.pairing (V i) (W j) = if i = j then 1 else 0)
    (u : Fin n ≃ T) (i : Fin n) (D : SchemeWeilDivisor A.X) :
    row A.regular (u i).val D =
      ∑ j, row A.regular (u i).val (W j) * A.regular.pairing (V j) D := by
  let C := Matrix.of fun i j ↦ V i (u j).val
  let B := Matrix.of fun i j ↦ row A.regular (u i).val (W j)
  let x := fun i ↦ row A.regular (u i).val D
  have eq : B * C = 1 := mul_eq_one_comm.mp (coordinates T V W sub dual u)
  have h : C *ᵥ x = fun j ↦ A.regular.pairing (V j) D :=
    funext fun j ↦ rows T u _ _ (sub j)
  have inv : B *ᵥ C *ᵥ x = x := by rw [mulVec_mulVec, eq, one_mulVec]
  rw [h] at inv
  exact (congrFun inv i).symm

/-- The dual tests are intersection with the section and with the negatives of
the total transforms. The component bound makes their right inverse square. -/
theorem fibreIndex (p : R.Presentation) {f : FibreCycles A.X} (hf : f ∈ R.fibres)
    (bound : f.cycle.support.card ≤ f.transforms.length + 1) :
    ∃ b : FibreChange R f.transforms.length, b.L = f.transforms.get ∧
      b.M.det.natAbs = (f.cycle f.G).toNat := by
  classical
  let L := f.transforms.get
  let V : Fin (f.transforms.length + 1) → SchemeWeilDivisor A.X := Fin.cons f.cycle L
  let W : Fin (f.transforms.length + 1) → SchemeWeilDivisor A.X := Fin.cons R.A (fun j ↦ -L j)
  have loc := p.localData f hf
  have fib := p.cycles f hf
  have mem (i) : L i ∈ f.transforms := List.get_mem _ _
  have cen (i) : L i ∈ R.centres := List.mem_flatMap.mpr ⟨f, hf, mem i⟩
  have inj : Function.Injective L :=
    List.nodup_iff_injective_get.mp ((List.nodup_flatMap.mp p.distinct).1 f hf)
  have sub (i) : (V i).support ⊆ f.cycle.support := by
    cases i using Fin.cases with
    | zero => exact Finset.Subset.refl _
    | succ i =>
      intro j hj
      have h : L i j ≠ 0 := Finsupp.mem_support_iff.mp hj
      have := (loc.exceptional _ (mem i)).1 j
      exact Finsupp.mem_support_iff.mpr (by omega)
  have dual (i j) : A.regular.pairing (V i) (W j) = if i = j then 1 else 0 := by
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [V, W, Fin.cons_zero,
      Fin.cons_succ, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _), Fin.succ_inj,
      map_neg, ite_true,
      ite_false]
    · rw [R.fibrePair fib, p.sectionDegree]
    · rename_i j
      rw [R.fibrePair fib, ← R.fibrePair p.fibre, pairing_comm, (p.vertical _ (cen j)).1,
        neg_zero]
    · rename_i i
      exact (p.vertical _ (cen i)).2
    · rename_i i j
      split
      · next e => subst j; rw [p.square _ (cen i), neg_neg]
      · next e => rw [p.disjoint _ (cen i) _ (cen j) (inj.ne e), neg_zero]
  have hg : f.G ∈ f.cycle.support := by
    by_contra bad
    have z : A.regular.pairing f.cycle R.H = 0 := by
      rw [expand_left]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [(loc.contracted i hi (by rintro rfl; contradiction)).1, mul_zero]
    rw [R.fibrePair fib, ← R.fibrePair p.fibre] at z
    exact p.horizontal.ne' z
  obtain ⟨u, u0⟩ := enumerate _ V W sub dual bound ⟨f.G, hg⟩
  let D := Matrix.of fun i j ↦ row A.regular (u i).val (W j)
  refine ⟨⟨fun i ↦ (u i.succ).val, L, D.submatrix Fin.succ Fin.succ,
    fun i ↦ D i.succ 0, ?_, ?_⟩, rfl, ?_⟩
  · intro i
    apply (loc.contracted _ (u i.succ).property ?_).1
    intro h
    exact i.succ_ne_zero (u.injective (by rw [u0]; exact Subtype.ext h))
  · intro i E
    rw [invertRows _ V W sub dual u, Fin.sum_univ_succ]
    simp only [V, Fin.cons_zero, Fin.cons_succ, R.fibrePair fib, R.fibrePair p.fibre]
    rfl
  · have eq := cofactorIndex _ _ (coordinates _ V W sub dual u)
    change (D.submatrix Fin.succ Fin.succ).det.natAbs = _
    rw [eq, Matrix.of_apply, u0]
    change (f.cycle f.G).natAbs = _
    have := loc.effective f.G
    omega

end Surfaces.Geonormal.PointSequence
