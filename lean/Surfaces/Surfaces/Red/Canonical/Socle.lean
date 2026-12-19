/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Primitive

/-! # The rational diagonal annihilator -/

public section
noncomputable section

namespace Surfaces.Red.Canonical

open scoped TensorProduct

variable (E : Type*) [Field E] {L ι : Type*} [Field L] [Algebra E L] [Fintype ι] {p : ℕ}

/-- The rational inverse dualizing line, inside the tensor square. -/
@[expose] def diagonal (w : L ⊗[E] L) : Prop := ∀ z : L, diff E z * w = 0

theorem top_diagonal [ExpChar L p] (ht : Frobenius.HeightOne p (algebraMap E L))
    {x : ι → L} (gen : Algebra.adjoin E (Set.range x) = ⊤) : diagonal E (top E p x) := by
  classical
  intro z
  have mem := KaehlerDifferential.one_smul_sub_smul_one_mem_ideal E z
  rw [← diff_span E x gen] at mem
  change _ ∈ Submodule.span (L ⊗[E] L) _ at mem
  change (1 ⊗ₜ[E] z - z ⊗ₜ[E] 1) * top E p x = 0
  generalize 1 ⊗ₜ[E] z - z ⊗ₜ[E] 1 = u at mem ⊢
  induction mem using Submodule.span_induction with
  | zero => exact zero_mul _
  | add a b _ _ ha hb => rw [add_mul, ha, hb, add_zero]
  | smul a b _ hb => rw [smul_mul_assoc, hb, smul_zero]
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    rw [top, volume, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc,
      ← pow_succ', Nat.sub_add_cancel (expChar_pos L p), Function.comp_apply, diff_nil E ht,
      zero_mul]

omit [Fintype ι] in
theorem tensor_gen (x : ι → L) (gen : Algebra.adjoin E (Set.range x) = ⊤)
    (z : L ⊗[E] L) : z ∈ Algebra.adjoin L (Set.range (diff E ∘ x)) := by
  let U := Algebra.adjoin L (Set.range (diff E ∘ x))
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => exact U.add_mem ha hb
  | tmul a b =>
    have h : b ∈ Algebra.adjoin E (Set.range x) := by rw [gen]; trivial
    have right : 1 ⊗ₜ[E] b ∈ U := by
      induction h using Algebra.adjoin_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        have d : diff E (x i) ∈ U := Algebra.subset_adjoin (Set.mem_range_self i)
        have h := U.add_mem d (U.algebraMap_mem (x i))
        change 1 ⊗ₜ[E] x i - x i ⊗ₜ[E] 1 + x i ⊗ₜ[E] 1 ∈ U at h
        rwa [sub_add_cancel] at h
      | algebraMap r =>
        have eq := TensorProduct.smul_tmul (R := E) r (1 : L) (1 : L)
        simp only [Algebra.smul_def, mul_one] at eq
        rw [← eq]
        exact U.algebraMap_mem _
      | add a b _ _ ha hb => rw [TensorProduct.tmul_add]; exact U.add_mem ha hb
      | mul a b _ _ ha hb =>
        simpa only [Algebra.TensorProduct.tmul_mul_tmul, one_mul] using U.mul_mem ha hb
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using U.smul_mem right a

variable {E}

theorem scalar [ExpChar L p] (hp : 1 < p) (ht : Frobenius.HeightOne p (algebraMap E L))
    {x : ι → L} (gen : Algebra.adjoin E (Set.range x) = ⊤) (nz : top E p x ≠ 0)
    {w : L ⊗[E] L} (ann : diagonal E w) : ∃ a : L, w = a • top E p x := by
  classical
  let d := diff E ∘ x
  have nil (i) : d i ^ p = 0 := diff_nil E ht _
  obtain ⟨c, eq⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp
    (span_monomials d hp nil (tensor_gen E x gen w))
  let t : ι → Fin p := fun _ ↦ ⟨p - 1, by omega⟩
  refine ⟨c t, ?_⟩
  rw [← eq, Finset.sum_eq_single t]
  · rfl
  · intro j _ hj
    by_cases hz : c j = 0
    · rw [hz, zero_smul]
    obtain ⟨a, ha, low⟩ := (Set.toFinite {a | c a ≠ 0 ∧ a ≠ t}).exists_minimal ⟨j, hz, hj⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha.2
    have lt : (a i).val ≠ p - 1 := fun h ↦ hi (Fin.ext h)
    let y := ∏ i, d i ^ (p - 1 - (a i).val)
    have kill : w * y = 0 := by
      have dvd : d i ∣ y := dvd_trans (dvd_pow_self _ (by omega : p - 1 - (a i).val ≠ 0))
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      obtain ⟨r, hr⟩ := dvd
      rw [hr, ← mul_assoc, mul_comm w, show d i * w = 0 from ann _, zero_mul]
    rw [← eq, Finset.sum_mul, Finset.sum_eq_single a] at kill
    · have prod : mon d a * y = top E p x := by
        unfold y mon top volume
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [smul_mul_assoc, prod] at kill
      exact (smul_ne_zero ha.1 nz kill).elim
    · intro b _ ne
      by_cases hb : c b = 0
      · simp [hb]
      have no : ¬ b ≤ a := by
        intro h
        have bt : b ≠ t := by
          rintro rfl
          have := h i
          change p - 1 ≤ (a i).val at this
          omega
        exact ne (le_antisymm h (low ⟨hb, bt⟩ h))
      obtain ⟨l, hl⟩ := not_forall.mp (show ¬ ∀ i, b i ≤ a i from no)
      unfold y mon
      rw [smul_mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_zero (Finset.mem_univ l),
        smul_zero]
      rw [← pow_add]
      exact pow_eq_zero_of_le (by omega) (nil l)
    · simp
  · simp

end Surfaces.Red.Canonical
