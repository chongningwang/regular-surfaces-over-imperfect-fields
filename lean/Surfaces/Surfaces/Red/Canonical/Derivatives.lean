/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Divisor
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Detecting a nonconstant minor by differentiation -/

public section
noncomputable section

namespace Surfaces.Red.Canonical

open scoped TensorProduct
open KaehlerDifferential Matrix

variable {E L ι : Type*} [Field E] [Field L] [Algebra E L] [Fintype ι] {p : ℕ}

theorem replace [ExpChar L p] [DecidableEq ι] (ht : Frobenius.HeightOne p (algebraMap E L))
    {x : ι → L} (gen : Algebra.adjoin E (Set.range x) = ⊤)
    {z : L} {v : ι → L} (eq : D E L z = ∑ i, v i • D E L (x i)) (i : ι) :
    top E p (Function.update x i z) = (v i ^ (p - 1)) • top E p x := by
  have : Nontrivial (L ⊗[E] L) :=
    (Algebra.TensorProduct.lmul' E (S := L)).toRingHom.domain_nontrivial
  have : ExpChar (L ⊗[E] L) p :=
    expChar_of_injective_algebraMap (algebraMap L (L ⊗[E] L)).injective p
  let M := (1 : Matrix ι ι L).updateRow i v
  have det : M.det = v i := by
    have e := (1 : Matrix ι ι L).det_updateRow_sum i v
    rw [show (∑ j, v j • (1 : Matrix ι ι L) j) = v from by
      ext k; simp [Finset.sum_apply, Matrix.one_apply], det_one, smul_eq_mul, mul_one] at e
    exact e
  rw [← det, Algebra.smul_def]
  apply volume_change (diff E ∘ x) (diff E ∘ Function.update x i z) _
    (diff_span E x gen) (fun j ↦ diff_nil E ht _) (fun j ↦ one_smul_sub_smul_one_mem_ideal E _) M
  intro j
  apply linear_part x _ (M j)
  by_cases hj : j = i
  · subst j
    simpa [M] using eq
  simp [M, hj, Matrix.updateRow_apply, Matrix.one_apply, ite_smul]

theorem differential_basis [ExpChar L p] (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E L))
    {x : ι → L} (gen : Algebra.adjoin E (Set.range x) = ⊤) (nz : top E p x ≠ 0) :
    ∃ b : Module.Basis ι L Ω[L⁄E], ∀ i, b i = D E L (x i) := by
  classical
  have li : LinearIndependent L (fun i ↦ D E L (x i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro v e i
    have eq := replace ht gen ((map_zero (D E L)).trans e.symm) i
    have zero : top E p (Function.update x i 0) = 0 := by
      unfold top volume
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [diff, zero_pow (by omega : p - 1 ≠ 0)]
    rw [zero] at eq
    exact of_not_not fun ne ↦ smul_ne_zero (pow_ne_zero _ ne) nz eq.symm
  have g : Generates E (⊤ : Subring L) x := by
    unfold Generates
    rw [Subring.coe_top, Set.univ_inter, ← Algebra.adjoin_eq_ring_closure, gen]
    rfl
  have sp : ⊤ ≤ Submodule.span L (Set.range fun i ↦ D E L (x i)) := by
    rw [← span_range_derivation E L]
    apply Submodule.span_le.mpr
    rintro _ ⟨z, rfl⟩
    obtain ⟨v, e⟩ := coefficients g (show z ∈ (⊤ : Subring L) from trivial)
    exact (Submodule.mem_span_range_iff_exists_fun L).mpr ⟨fun i ↦ v i, e.symm⟩
  exact ⟨Module.Basis.mk li sp, fun i ↦ by rw [Module.Basis.mk_apply]⟩

theorem rational_basis [ExpChar L p] (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E L))
    {x : ι → L} (gen : Algebra.adjoin E (Set.range x) = ⊤) (nz : top E p x ≠ 0) :
    ∃ b : Module.Basis (ι → Fin p) E L, ∀ i, b i = mon x i := by
  classical
  have sp : Submodule.span E (Set.range (mon (p := p) x)) = ⊤ := by
    apply top_unique
    exact fun z _ ↦ span_powers x hp (fun i ↦ ht (x i)) (by rw [gen]; trivial)
  have : Module.Finite E L := Module.finite_def.mpr (sp ▸ Submodule.fg_span (Set.finite_range _))
  have h :=
    (independent (L := L) (diff E ∘ x) (fun i ↦ diff_nil E ht _) nz).fintype_card_le_finrank
  rw [Module.finrank_baseChange] at h
  exact ⟨Module.Basis.mk (linearIndependent_of_top_le_span_of_card_le_finrank sp.ge h) sp.ge,
    fun i ↦ by rw [Module.Basis.mk_apply]⟩

private theorem log_mon [DecidableEq ι] (x : ι → L) (a : ι → Fin p)
    (i : ι) (δ : Derivation E L L) (hd : ∀ j, δ (x j) = if i = j then 1 else 0) :
    x i * δ (mon x a) = (a i).val • mon x a := by
  let S := Finset.univ.erase i
  have kill (s : Finset ι) (hi : i ∉ s) : δ (∏ j ∈ s, x j ^ (a j).val) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      simp only [Finset.mem_insert, not_or] at hi
      rw [Finset.prod_insert hj, δ.leibniz, δ.leibniz_pow, hd, ite_eq_right hi.1, ih hi.2]
      simp
  have e : x i * δ (x i ^ (a i).val) = (a i).val • x i ^ (a i).val := by
    rw [δ.leibniz_pow, hd, ite_eq_left rfl, smul_eq_mul, mul_one, mul_smul_comm]
    by_cases h : (a i).val = 0
    · simp [h]
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  unfold mon
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), δ.leibniz, kill S (Finset.notMem_erase _ _),
    smul_zero, zero_add, smul_eq_mul, mul_left_comm, e, mul_smul_comm, mul_comm]

/-- The common kernel of the coordinate derivations is the downstairs field. -/
theorem constants [ExpChar L p] (hp : 1 < p) (ht : Frobenius.HeightOne p (algebraMap E L))
    {x : ι → L} (gen : Algebra.adjoin E (Set.range x) = ⊤) (nz : top E p x ≠ 0)
    {z : L} (hz : D E L z = 0) : ∃ e : E, algebraMap E L e = z := by
  classical
  have : CharP L p := by
    cases ‹ExpChar L p› with
    | zero => omega
    | prime => assumption
  obtain ⟨b, hb⟩ := differential_basis hp ht gen nz
  obtain ⟨u, hu⟩ := rational_basis hp ht gen nz
  let c := u.repr z
  let t : ι → Fin p := fun _ ↦ ⟨0, by omega⟩
  have zero (a : ι → Fin p) (ha : a ≠ t) : c a = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    let δ := (b.coord i).compDer (D E L)
    have hd (j) : δ (x j) = if i = j then 1 else 0 := by
      change (b.repr (D E L (x j))) i = _
      rw [← hb, b.repr_self, Finsupp.single_apply]
      simp [eq_comm]
    have eq : x i * δ (∑ a, c a • u a) = 0 := by
      rw [show ∑ a, c a • u a = z from u.sum_repr z]
      change x i * b.coord i (D E L z) = 0
      rw [hz, map_zero, mul_zero]
    have aux : ∑ j, ((j i).val • c j) • u j = 0 := by
      rw [← eq, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [δ.map_smul, mul_smul_comm, hu, log_mon x j i δ hd, smul_comm, smul_assoc]
    have e := Fintype.linearIndependent_iff.mp u.linearIndependent _ aux a
    rw [nsmul_eq_mul] at e
    refine (mul_eq_zero.mp e).resolve_left fun h ↦ hi (Fin.ext ?_)
    have h' := congrArg (algebraMap E L) h
    rw [map_natCast, map_zero] at h'
    exact Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp h') (a i).isLt
  refine ⟨c t, ?_⟩
  calc
    _ = c t • u t := by simp [hu, t, mon, Algebra.smul_def]
    _ = ∑ i, c i • u i := by
      symm
      exact Finset.sum_eq_single_of_mem t (Finset.mem_univ _) fun i _ hi ↦ by
        rw [zero i hi, zero_smul]
    _ = z := u.sum_repr z

end Surfaces.Red.Canonical
