/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.Ideal.Cotangent.Basic
public import Surfaces.Geonormal.PowerSeriesPresentation
import all Surfaces.Geonormal.PowerSeriesPresentation
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Trunc

/-! # The truncated parameter ring and conormal module in Theorem 8.3 -/

public section
noncomputable section

namespace Surfaces.Geonormal.Taylor

open MvPowerSeries IsLocalRing

variable {K ι A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Write a series as a series in the fiber variables over K[[t]]. -/
def regroup : Ambient ι K ≃ₐ[K] MvPowerSeries ι (PowerSeries K) :=
  (renameEquiv K (Equiv.sumComm Unit ι)).trans (sumAlgEquiv K K ι Unit)

/-- Restrict to the parameter axis. -/
def axis : Ambient ι K →ₐ[K] PowerSeries K where
  __ := constantCoeff.comp (regroup (K := K) (ι := ι)).toRingEquiv.toRingHom
  commutes' a := by
    change constantCoeff (regroup (algebraMap K (Ambient ι K) a)) = _
    change constantCoeff (sumAlgEquiv K K ι Unit (rename (Equiv.sumComm Unit ι) (C a))) = _
    rw [rename_C, sumAlgEquiv_C, constantCoeff_C]
    rfl

theorem regroup_X (i : ι) : regroup (X (.inr i) : Ambient ι K) = X i := by
  change sumAlgEquiv K K ι Unit (rename (Equiv.sumComm Unit ι) (X (.inr i))) = _
  rw [rename_X]
  exact sumAlgEquiv_X_inl i

theorem axis_parameter : axis (parameter : Ambient ι K) = PowerSeries.X := by
  have e : regroup (parameter : Ambient ι K) = C (PowerSeries.X : PowerSeries K) := by
    unfold parameter
    change sumAlgEquiv K K ι Unit (rename (Equiv.sumComm Unit ι) (X (.inl ()))) = _
    rw [rename_X]
    exact sumAlgEquiv_X_inr ()
  change constantCoeff (regroup (parameter : Ambient ι K)) = _
  rw [e, constantCoeff_C]

theorem axis_X (i : ι) : axis (X (.inr i) : Ambient ι K) = 0 := by
  change constantCoeff (regroup (X (.inr i) : Ambient ι K)) = 0
  rw [regroup_X, constantCoeff_X]

theorem axis_surj : Function.Surjective (axis : Ambient ι K →ₐ[K] PowerSeries K) := by
  intro x
  refine ⟨regroup.symm (C x), ?_⟩
  change constantCoeff (regroup (regroup.symm (C x) : Ambient ι K)) = x
  rw [AlgEquiv.apply_symm_apply, constantCoeff_C]

def gen (n : ℕ) : Unit ⊕ ι → Ambient ι K := Sum.elim (fun _ ↦ parameter ^ n) (fun i ↦ X (.inr i))

def cut (n : ℕ) : Ideal (Ambient ι K) := Ideal.span (Set.range (gen n))

theorem gen_mem (n : ℕ) (i : Unit ⊕ ι) : gen n i ∈ (cut n : Ideal (Ambient ι K)) :=
  Ideal.subset_span ⟨i, rfl⟩

variable [Finite ι]
theorem axis_mem (n : ℕ) (a : Ambient ι K) :
    a ∈ cut n ↔ PowerSeries.X ^ n ∣ axis a := by
  constructor
  · have le : (cut n : Ideal (Ambient ι K)) ≤
        Ideal.comap axis (Ideal.span {PowerSeries.X ^ n}) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨(_ | i), rfl⟩
      · change axis (parameter ^ n : Ambient ι K) ∈ Ideal.span _
        rw [map_pow, axis_parameter]
        exact Ideal.subset_span rfl
      · change axis (X (.inr i) : Ambient ι K) ∈ Ideal.span _
        rw [axis_X]
        exact Ideal.zero_mem _
    exact fun h ↦ Ideal.mem_span_singleton.mp (le h)
  · rintro ⟨b, hb⟩
    obtain ⟨c, rfl⟩ := axis_surj (ι := ι) b
    have zero : regroup (a - parameter ^ n * c) ∈ Ideal.span (Set.range X) := by
      rw [mem_span_range_X_iff]
      change axis (a - parameter ^ n * c) = 0
      rw [map_sub, map_mul, map_pow, axis_parameter, hb, sub_self]
    have le : Ideal.span (Set.range X) ≤
        Ideal.comap regroup.symm (cut n : Ideal (Ambient ι K)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change regroup.symm (X i) ∈ cut n
      rw [← regroup_X (K := K) i, AlgEquiv.symm_apply_apply]
      exact gen_mem n (.inr i)
    have mem := Ideal.mem_comap.mp (le zero)
    rw [AlgEquiv.symm_apply_apply] at mem
    have hn : parameter ^ n * c ∈ cut n := Ideal.mul_mem_right c _ (gen_mem n (.inl ()))
    simpa using (cut n).add_mem mem hn

/-- The parameter axis modulo its n-th power is the truncated polynomial algebra. -/
def truncEquiv (K : Type*) [Field K] (n : ℕ) :
    (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ n}) ≃ₐ[K]
    PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K) ^ n} := by
  let q := Ideal.Quotient.mkₐ K (Ideal.span {(PowerSeries.X : PowerSeries K) ^ n})
  let f : Polynomial K →ₐ[K] _ := q.comp (Polynomial.coeToPowerSeries.algHom K)
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨PowerSeries.trunc n a, Eq.symm (Ideal.Quotient.eq.mpr ?_)⟩
    change a - (↑(PowerSeries.trunc n a) : PowerSeries K) ∈ _
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro i hi
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [hi]
  have ker : Ideal.span {(Polynomial.X : Polynomial K) ^ n} = RingHom.ker f := by
    ext P
    rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff, RingHom.mem_ker]
    change _ ↔ Ideal.Quotient.mk _ (↑P : PowerSeries K) = 0
    simp only [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      PowerSeries.X_pow_dvd_iff, Polynomial.coeff_coe]
  exact (Ideal.quotientEquivAlgOfEq K ker).trans (Ideal.quotientKerAlgEquivOfSurjective onto)

variable (φ : Ambient ι K →ₐ[K] A) (n : ℕ)

def sliceIdeal := (cut n).map φ

omit [Finite ι] in
theorem pullback (hs : Function.Surjective φ) (hk : RingHom.ker φ ≤ cut n ^ 2)
    {a : Ambient ι K} {k : ℕ} (le : k ≤ 2) :
    φ a ∈ sliceIdeal φ n ^ k ↔ a ∈ cut n ^ k := by
  change a ∈ Ideal.comap φ (Ideal.map φ (cut n) ^ k) ↔ _
  rw [← Ideal.map_pow, Ideal.comap_map_of_surjective φ hs, ← RingHom.ker_eq_comap_bot,
    sup_eq_left.mpr (hk.trans (Ideal.pow_le_pow_right le))]

def sliceEquiv (hs : Function.Surjective φ) (hk : RingHom.ker φ ≤ cut n ^ 2) :
    (A ⧸ sliceIdeal φ n) ≃ₐ[K] Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ n} := by
  let f := (Ideal.Quotient.mkₐ K (sliceIdeal φ n)).comp φ
  let g := (Ideal.Quotient.mkₐ K (Ideal.span {(PowerSeries.X : PowerSeries K) ^ n})).comp
    (axis (ι := ι))
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective.comp hs
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective.comp axis_surj
  have eq : RingHom.ker f = RingHom.ker g := by
    ext a
    change Ideal.Quotient.mk _ (φ a) = 0 ↔ Ideal.Quotient.mk _ (axis a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      ← axis_mem]
    simpa only [pow_one] using pullback φ n hs hk (a := a) (k := 1) (by decide)
  exact (Ideal.quotientKerAlgEquivOfSurjective hf).symm.trans
    ((Ideal.quotientEquivAlgOfEq K eq).trans
      ((Ideal.quotientKerAlgEquivOfSurjective hg).trans (truncEquiv K n).symm))

theorem slice_finrank (hs : Function.Surjective φ) (hk : RingHom.ker φ ≤ cut n ^ 2) :
    Module.finrank K (A ⧸ sliceIdeal φ n) = n := by
  rw [(sliceEquiv φ n hs hk).toLinearEquiv.finrank_eq, finrank_quotient_span_eq_natDegree,
    Polynomial.natDegree_X_pow]

private theorem axis_square {a : Ambient ι K} (h : a ∈ cut n ^ 2) :
    PowerSeries.X ^ n * PowerSeries.X ^ n ∣ axis a := by
  rw [sq] at h
  refine Submodule.mul_induction_on h ?_ ?_
  · intro x hx y hy
    rw [map_mul]
    exact mul_dvd_mul ((axis_mem n x).mp hx) ((axis_mem n y).mp hy)
  · intro x y hx hy
    rw [map_add]
    exact dvd_add hx hy

/-- Every linear relation modulo the square has coefficients in the ideal. -/
theorem coefficients_mem [Fintype ι] (a : Unit ⊕ ι → Ambient ι K)
    (h : ∑ i, a i * gen n i ∈ cut n ^ 2) (i : Unit ⊕ ι) : a i ∈ cut n := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_unique] at h
  change a (.inl ()) * parameter ^ n + ∑ j, a (.inr j) * X (.inr j) ∈ cut n ^ 2 at h
  cases i with
  | inl u =>
    have div := axis_square n h
    simp only [map_add, map_sum, map_mul, map_pow, axis_parameter, axis_X, mul_zero,
      Finset.sum_const_zero, add_zero] at div
    rw [axis_mem]
    exact (mul_dvd_mul_iff_right (pow_ne_zero n PowerSeries.X_ne_zero)).mp div
  | inr i =>
    let q := Ideal.Quotient.mk (cut n : Ideal (Ambient ι K))
    let D := pderiv (R := K) (.inr i : Unit ⊕ ι)
    have der := derivative_mem D (cut n) 1 h
    rw [pow_one] at der
    have zero : q (D _) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr der
    have qt : q (parameter ^ n) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (gen_mem n (.inl ()))
    have qx (j : ι) : q (X (.inr j)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (gen_mem n (.inr j))
    have dt : D parameter = 0 := pderiv_X_of_ne (by simp)
    have dx (j : ι) : D (X (.inr j)) = if j = i then 1 else 0 := by
      by_cases e : j = i
      · subst j
        simp [D, pderiv_X_self]
      · simp [e, D, pderiv_X_of_ne]
    simp only [map_add, map_sum, D.leibniz, D.leibniz_pow, dt, smul_zero, dx, smul_eq_mul,
      map_mul, qx, qt, mul_zero, zero_mul, add_zero, zero_add] at zero
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [q, apply_ite] using zero

def sliceGen (i : Unit ⊕ ι) : sliceIdeal φ n :=
  ⟨φ (gen n i), Ideal.mem_map_of_mem φ (gen_mem n i)⟩

omit [Finite ι] in
theorem span_slice : Ideal.span (Set.range fun i ↦ (sliceGen φ n i : A)) = sliceIdeal φ n := by
  change Ideal.span (Set.range (φ ∘ gen n)) = Ideal.map φ (Ideal.span (Set.range (gen n)))
  rw [Ideal.map_span, ← Set.range_comp]

/-- The images of the displayed generators form a basis over the quotient ring. -/
def sliceBasis (hs : Function.Surjective φ) (hk : RingHom.ker φ ≤ cut n ^ 2) :
    Module.Basis (Unit ⊕ ι) (A ⧸ sliceIdeal φ n) (sliceIdeal φ n).Cotangent := by
  classical
  letI := Fintype.ofFinite ι
  refine Module.Basis.mk (v := fun i ↦ (sliceIdeal φ n).toCotangent (sliceGen φ n i))
    ?_ (Ideal.span_range_toCotangent_eq_top (f := sliceGen φ n) (span_slice φ n)).ge
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left g
  obtain ⟨a, rfl⟩ := hs.comp_left b
  simp only [Function.comp_apply, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul,
    ← map_smul, ← map_sum, Ideal.toCotangent_eq_zero, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, smul_eq_mul] at hg
  have rel : φ (∑ j, a j * gen n j) ∈ sliceIdeal φ n ^ 2 := by
    rw [map_sum]
    simp only [map_mul]
    exact hg
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_map_of_mem φ (coefficients_mem n a ((pullback φ n hs hk le_rfl).mp rel) i)

theorem sliceBasis_apply (hs : Function.Surjective φ) (hk : RingHom.ker φ ≤ cut n ^ 2)
    (i : Unit ⊕ ι) :
    sliceBasis φ n hs hk i = (sliceIdeal φ n).toCotangent (sliceGen φ n i) := by
  unfold sliceBasis
  exact Module.Basis.mk_apply _ _ _

omit [Finite ι] in
theorem correction_mem_cube {p : ℕ} (bound : 3 * n ≤ p) (h : Ambient ι K) :
    parameter ^ p * h ∈ cut n ^ 3 := by
  have mem : (parameter ^ n : Ambient ι K) ∈ cut n := gen_mem n (.inl ())
  have cube := Ideal.pow_mem_pow mem 3
  rw [← pow_mul, Nat.mul_comm] at cube
  exact Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (pow_dvd_pow _ bound) cube)

theorem fiber_mem_square (f : MvPowerSeries ι K) (order : f ∈ maximalIdeal _ ^ 2) :
    includeFiber f ∈ cut n ^ 2 := by
  have le : Ideal.map includeFiber (maximalIdeal (MvPowerSeries ι K)) ≤ cut n := by
    rw [maximalIdeal_eq_span_range_X, Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change includeFiber (X i) ∈ cut n
    rw [includeFiber_X]
    exact gen_mem n (.inr i)
  apply Ideal.pow_right_mono le 2
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ order

theorem kernel_mem_square {κ : Type*} {p : ℕ} (bound : 3 * n ≤ p)
    (f : κ → MvPowerSeries ι K) (h : κ → Ambient ι K)
    (order : ∀ i, f i ∈ maximalIdeal _ ^ 2)
    (ker : RingHom.ker φ =
      Ideal.span (Set.range fun i ↦ includeFiber (f i) + parameter ^ p * h i)) :
    RingHom.ker φ ≤ cut n ^ 2 := by
  rw [ker, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact Ideal.add_mem _ (fiber_mem_square n _ (order i))
    (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) (correction_mem_cube n bound (h i)))

omit [Finite ι] in
/-- The quadratic and higher equations vanish modulo the square, and the
terms involving t to the p-th power vanish modulo the cube. -/
theorem equations_mod_cube {κ : Type*} {p : ℕ} (bound : 3 * n ≤ p)
    (f : κ → MvPowerSeries ι K) (h : κ → Ambient ι K)
    (ker : RingHom.ker φ =
      Ideal.span (Set.range fun i ↦ includeFiber (f i) + parameter ^ p * h i)) :
    RingHom.ker φ ⊔ cut n ^ 3 = Ideal.span (Set.range (includeFiber ∘ f)) ⊔ cut n ^ 3 := by
  rw [ker]
  apply le_antisymm
  · refine sup_le (Ideal.span_le.mpr ?_) le_sup_right
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, Ideal.subset_span ⟨i, rfl⟩, _,
      correction_mem_cube n bound (h i), rfl⟩
  · refine sup_le (Ideal.span_le.mpr ?_) le_sup_right
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, Ideal.subset_span ⟨i, rfl⟩, _,
      (cut n ^ 3 : Ideal (Ambient ι K)).neg_mem (correction_mem_cube n bound (h i)), by simp⟩

theorem cut_radical : maximalIdeal (Ambient ι K) ≤ (cut n).radical := by
  rw [maximalIdeal_eq_span_range_X, Ideal.span_le]
  rintro _ ⟨(_ | i), rfl⟩
  · exact ⟨n, gen_mem n (.inl ())⟩
  · exact Ideal.le_radical (gen_mem n (.inr i))

end Surfaces.Geonormal.Taylor
