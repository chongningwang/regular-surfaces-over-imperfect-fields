/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.PowerSeriesPresentation
import all Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.MvPowerSeries.Basic
import all Surfaces.Geonormal.PowerSeriesPresentation

/-! # Splitting a rank-two quadratic term in Theorem 8.3 -/

public section
noncomputable section

namespace Surfaces.Geonormal.Taylor.RankTwo

open IsLocalRing MvPowerSeries

variable {K : Type*} [Field K]

abbrev A (K : Type*) [Field K] := Ambient (Fin 2) K
abbrev m (K : Type*) [Field K] := maximalIdeal (A K)
def x : A K := X (.inr 0)
def y : A K := X (.inr 1)
def t : A K := parameter

theorem generators : m K = Ideal.span {t, x, y} := by
  rw [m, maximalIdeal_eq_span_range_X]
  congr 1
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    rcases i with ⟨⟩ | i
    · exact Or.inl rfl
    · fin_cases i
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨.inl (), rfl⟩
    · exact ⟨.inr 0, rfl⟩
    · exact ⟨.inr 1, rfl⟩

theorem t_mem : (t : A K) ∈ m K := by
  rw [generators]
  exact Ideal.subset_span (Or.inl rfl)

/-- Separate the pure parameter term, keeping the order of the two coefficients. -/
theorem split {n : ℕ} {z : A K} (hz : z ∈ m K ^ (n + 1)) :
    ∃ a ∈ m K ^ n, ∃ b ∈ m K ^ n, ∃ r : A K, z = x * b + y * a + t ^ (n + 1) * r := by
  induction n generalizing z with
  | zero =>
    rw [pow_one, generators] at hz
    obtain ⟨r, w, hw, rfl⟩ := Ideal.mem_span_insert.mp hz
    obtain ⟨b, a, rfl⟩ := Ideal.mem_span_pair.mp hw
    exact ⟨a, by simp, b, by simp, r, by ring⟩
  | succ n ih =>
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro u hu v hv
      rw [generators] at hv
      obtain ⟨r, w, hw, rfl⟩ := Ideal.mem_span_insert.mp hv
      obtain ⟨d, c, rfl⟩ := Ideal.mem_span_pair.mp hw
      obtain ⟨a, ha, b, hb, q, eq⟩ := ih (Ideal.mul_mem_right r _ hu)
      have lift (a : A K) (ha : a ∈ m K ^ n) : a * t ∈ m K ^ (n + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul ha t_mem
      refine ⟨a * t + u * c, Ideal.add_mem _ (lift a ha) (Ideal.mul_mem_right _ _ hu),
        b * t + u * d, Ideal.add_mem _ (lift b hb) (Ideal.mul_mem_right _ _ hu), q, ?_⟩
      rw [mul_add, ← mul_assoc u r, eq, pow_succ t (n + 1)]
      ring
    · rintro u v ⟨a, ha, b, hb, r, rfl⟩ ⟨c, hc, d, hd, q, rfl⟩
      exact ⟨a + c, Ideal.add_mem _ ha hc, b + d, Ideal.add_mem _ hb hd, r + q, by ring⟩

def pureT : PowerSeries K →ₐ[K] A K := PowerSeries.toMvPowerSeries (.inl ())

theorem pureT_X : pureT (PowerSeries.X : PowerSeries K) = t := by
  exact PowerSeries.toMvPowerSeries_X _

/-- The corrections to x and y start in degree two. -/
structure Approx (F : A K) (n : ℕ) where
  a : A K
  b : A K
  h : PowerSeries K
  ha : a ∈ m K ^ 2
  hb : b ∈ m K ^ 2
  err : F - ((x + a) * (y + b) + pureT h) ∈ m K ^ (n + 3)

variable {F : A K} {n : ℕ}

def Approx.Close (u : Approx F n) (v : Approx F (n + 1)) : Prop :=
  v.a - u.a ∈ m K ^ (n + 2) ∧ v.b - u.b ∈ m K ^ (n + 2) ∧
    PowerSeries.X ^ (n + 3) ∣ v.h - u.h

/-- Absorb the mixed part by a coordinate change and keep one scalar coefficient. -/
theorem Approx.improve (u : Approx F n) : ∃ v : Approx F (n + 1), u.Close v := by
  obtain ⟨a, ha, b, hb, r, e⟩ := split (n := n + 2) u.err
  let c := constantCoeff r
  have hr : r - C c ∈ m K := by
    rw [m, maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker, map_sub, constantCoeff_C]
    exact sub_self _
  have le : m K ^ (n + 2) ≤ m K ^ 2 := Ideal.pow_le_pow_right (by omega)
  let h := PowerSeries.X ^ (n + 3) * PowerSeries.C c
  refine ⟨⟨u.a + a, u.b + b, u.h + h, Ideal.add_mem _ u.ha (le ha),
    Ideal.add_mem _ u.hb (le hb), ?_⟩, ?_⟩
  · have eh : pureT h = (t : A K) ^ (n + 3) * C c := by
      unfold h
      rw [map_mul, map_pow, pureT_X]
      exact congrArg _ (PowerSeries.toMvPowerSeries_C _ _)
    have rem : (t : A K) ^ (n + 3) * (r - C c) ∈ m K ^ (n + 1 + 3) := by
      rw [show n + 1 + 3 = n + 3 + 1 by omega, pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow t_mem _) hr
    have prod {p q : A K} (hp : p ∈ m K ^ 2) (hq : q ∈ m K ^ (n + 2)) :
        p * q ∈ m K ^ (n + 1 + 3) := by
      rw [show n + 1 + 3 = 2 + (n + 2) by omega, pow_add]
      exact Ideal.mul_mem_mul hp hq
    rw [map_add, eh]
    convert (m K ^ (n + 1 + 3)).sub_mem rem
      (Ideal.add_mem _ (prod u.ha hb) (prod (Ideal.add_mem _ u.hb (le hb)) ha)) using 1
    linear_combination e
  · simp only [Close, add_sub_cancel_left]
    exact ⟨ha, hb, dvd_mul_right _ _⟩

private theorem adicLimit {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (f : ℕ → R) (k : ℕ) (step : ∀ n, f (n + 1) - f n ∈ I ^ (n + k)) :
    ∃ L, ∀ n, L - f n ∈ I ^ (n + k) := by
  have aux {a b : ℕ} (le : a ≤ b) : f b - f a ∈ I ^ (a + k) := by
    induction b, le using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [← sub_add_sub_cancel (f (b + 1)) (f b) (f a)]
      exact Ideal.add_mem _ (Ideal.pow_le_pow_right (by omega : a + k ≤ b + k) (step b)) ih
  obtain ⟨L, h⟩ := IsPrecomplete.prec' (I := I) f (by
    intro a b hab
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_sub]
    exact (I ^ a).neg_mem (Ideal.pow_le_pow_right (by omega : a ≤ a + k) (aux hab)))
  refine ⟨L, fun n ↦ ?_⟩
  have hn := h (n + k)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hn
  rw [← sub_add_sub_cancel L (f (n + k)) (f n), ← neg_sub (f (n + k)) L]
  exact Ideal.add_mem _ ((I ^ (n + k)).neg_mem hn) (aux (by omega))

theorem complete : IsAdicComplete (m K) (A K) := by
  rw [m, maximalIdeal_eq_span_range_X]
  infer_instance

private theorem separated {z : A K} (h : ∀ n : ℕ, z ∈ m K ^ n) : z = 0 := by
  have hz : z ∈ ⨅ n : ℕ, m K ^ n := Ideal.mem_iInf.mpr h
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top,
    Ideal.mem_bot] at hz

/-- All mixed terms disappear in the adic limit. -/
theorem splitting (hf : F - x * y ∈ m K ^ 3) :
    ∃ a ∈ m K ^ 2, ∃ b ∈ m K ^ 2, ∃ h : PowerSeries K,
      PowerSeries.X ^ 3 ∣ h ∧ F = (x + a) * (y + b) + pureT h := by
  let u₀ : Approx F 0 := ⟨0, 0, 0, by simp, by simp, by simpa using hf⟩
  let u : ∀ n, Approx F n := Nat.rec u₀ fun _ v ↦ v.improve.choose
  have step (n : ℕ) : (u n).Close (u (n + 1)) := (u n).improve.choose_spec
  have := complete (K := K)
  obtain ⟨a, ha⟩ := adicLimit (m K) (fun n ↦ (u n).a) 2 (fun n ↦ (step n).1)
  obtain ⟨b, hb⟩ := adicLimit (m K) (fun n ↦ (u n).b) 2 (fun n ↦ (step n).2.1)
  obtain ⟨h, hh⟩ := adicLimit (Ideal.span {PowerSeries.X}) (fun n ↦ (u n).h) 3 (by
    intro n
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact (step n).2.2)
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hh
  refine ⟨a, ?_, b, ?_, h, ?_, sub_eq_zero.mp (separated fun n ↦ ?_)⟩
  · simpa using (show a - 0 ∈ m K ^ 2 from ha 0)
  · simpa using (show b - 0 ∈ m K ^ 2 from hb 0)
  · simpa using (show PowerSeries.X ^ 3 ∣ h - 0 from hh 0)
  let q := Ideal.Quotient.mk (m K ^ n)
  have ea : q a = q (u n).a :=
    Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right (by omega : n ≤ n + 2) (ha n))
  have eb : q b = q (u n).b :=
    Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right (by omega : n ≤ n + 2) (hb n))
  have eh : q (pureT h) = q (pureT (u n).h) := by
    apply Ideal.Quotient.eq.mpr
    obtain ⟨r, er⟩ := hh n
    rw [← map_sub, er, map_mul, map_pow, pureT_X]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega : n ≤ n + 3)
      (Ideal.pow_mem_pow t_mem _))
  have e : q F = q ((x + (u n).a) * (y + (u n).b) + pureT (u n).h) :=
    Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right (by omega : n ≤ n + 3) (u n).err)
  apply Ideal.Quotient.eq.mp
  change q F = q _
  simp only [e, map_add, map_mul, ea, eb, eh]

private theorem injective {R : Type*} [CommRing R] [IsNoetherianRing R]
    (φ : R →+* R) (hs : Function.Surjective φ) : Function.Injective φ := by
  have aux (I : Ideal R) : ¬ I < Ideal.comap φ I := by
    induction I using WellFoundedGT.induction with
    | ind I ih =>
      intro h
      exact ih _ h (lt_of_le_of_ne (Ideal.comap_mono h.le)
        (fun e ↦ h.ne (Ideal.comap_injective_of_surjective φ hs e)))
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_comap_bot]
  exact (bot_le.eq_or_lt.resolve_right (aux ⊥)).symm

private theorem change_variables (v : Unit ⊕ Fin 2 → A K)
    (eq : Ideal.span (Set.range v) = m K) :
    ∃ e : A K ≃ₐ[K] A K, ∀ i, e (X i) = v i := by
  have := complete (K := K)
  have onto : Function.Surjective ((Ideal.Quotient.mk (m K)).comp (algebraMap K (A K))) :=
    bijective_algebraMap_residueField.surjective
  obtain ⟨φ, hs, hc, hv⟩ := exists_surjective_ringHom_of_isAdicComplete _ onto v eq
  let ψ : A K →ₐ[K] A K := { φ with commutes' := fun c ↦ DFunLike.congr_fun hc c }
  exact ⟨AlgEquiv.ofBijective ψ ⟨injective φ hs, hs⟩, hv⟩

/-- A perturbation of x and y by terms of order two is a change of coordinates over K. -/
theorem coordinates {a b : A K} (ha : a ∈ m K ^ 2) (hb : b ∈ m K ^ 2) :
    ∃ e : A K ≃ₐ[K] A K, e t = t ∧ e x = x + a ∧ e y = y + b := by
  let v : Unit ⊕ Fin 2 → A K :=
    Sum.elim (fun _ ↦ t) (fun i ↦ if i = 0 then x + a else y + b)
  have vx : v (.inr 0) = x + a := by simp [v]
  have vy : v (.inr 1) = y + b := by simp [v]
  let I := Ideal.span (Set.range v)
  have eq : I = m K := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have lin (j : Unit ⊕ Fin 2) : (X j : A K) ∈ m K := by
        rw [m, maximalIdeal_eq_span_range_X]
        exact Ideal.subset_span ⟨j, rfl⟩
      rcases i with ⟨⟩ | i
      · exact t_mem
      · fin_cases i
        · change x + a ∈ m K
          exact Ideal.add_mem _ (lin (.inr 0)) (Ideal.pow_le_self (by decide : 2 ≠ 0) ha)
        · change y + b ∈ m K
          exact Ideal.add_mem _ (lin (.inr 1)) (Ideal.pow_le_self (by decide : 2 ≠ 0) hb)
    · refine Submodule.le_of_le_smul_of_le_jacobson (m K).fg_of_isNoetherianRing
        (ringJacobson_eq_maximalIdeal (A K)).ge ?_
      change m K ≤ I ⊔ m K * m K
      rw [← sq]
      conv_lhs => rw [generators]
      apply Ideal.span_le.mpr
      rintro _ (rfl | rfl | rfl)
      · exact Ideal.mem_sup_left (Ideal.subset_span ⟨.inl (), rfl⟩)
      · exact Submodule.mem_sup.mpr ⟨_, Ideal.subset_span ⟨_, vx⟩, -a,
          (m K ^ 2).neg_mem ha, by simp⟩
      · exact Submodule.mem_sup.mpr ⟨_, Ideal.subset_span ⟨_, vy⟩, -b,
          (m K ^ 2).neg_mem hb, by simp⟩
  obtain ⟨e, hv⟩ := change_variables v eq
  exact ⟨e, hv (.inl ()), (hv (.inr 0)).trans vx, (hv (.inr 1)).trans vy⟩

theorem fixes_parameter_series (e : A K ≃ₐ[K] A K) (ht : e t = t) (h : PowerSeries K) :
    e (pureT h) = pureT h := by
  apply sub_eq_zero.mp
  apply separated
  intro n
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    let r := PowerSeries.mk fun i ↦ PowerSeries.coeff (i + 1) h
    have eq : pureT h = pureT r * t + algebraMap K (A K) (PowerSeries.constantCoeff h) := by
      conv_lhs => rw [PowerSeries.eq_shift_mul_X_add_const h, map_add, map_mul, pureT_X]
      exact congrArg _ (pureT.commutes _)
    rw [eq, map_add, map_mul, ht, e.commutes, add_sub_add_right_eq_sub, ← sub_mul, pow_succ]
    exact Ideal.mul_mem_mul (ih r) t_mem

private theorem not_prime_xy : ¬ (Ideal.span {(x : A K) * y}).IsPrime := by
  intro hp
  have aux {u v : A K} (hu : u ≠ 0) (hv : v ∈ m K) (h : u * v ∣ u) : False := by
    obtain ⟨r, hr⟩ := h
    have eq : 1 = v * r := mul_left_cancel₀ hu (by rw [mul_one, ← mul_assoc]; exact hr)
    exact (maximalIdeal.isMaximal _).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hv (isUnit_of_dvd_one ⟨r, eq⟩))
  rcases hp.mem_or_mem (Ideal.subset_span (Set.mem_singleton (x * y))) with h | h
  · exact aux (u := x) (v := y)
      (X_ne_zero (R := K) (σ := Unit ⊕ Fin 2) (.inr 0)) (by
      rw [m, maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker, y, constantCoeff_X])
      (Ideal.mem_span_singleton.mp h)
  · rw [mul_comm] at h
    exact aux (u := y) (v := x)
      (X_ne_zero (R := K) (σ := Unit ⊕ Fin 2) (.inr 1)) (by
      rw [m, maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker, x, constantCoeff_X])
      (Ideal.mem_span_singleton.mp h)

/-- Primality excludes a formal double crossing. -/
theorem exclude_of_prime (hp : (Ideal.span {F}).IsPrime)
    (e : A K ≃ₐ[K] A K) (_ : e t = t) (he : e F = x * y) : False := by
  have hq := Ideal.map_isPrime_of_equiv e (I := Ideal.span {F})
  rw [Ideal.map_span, Set.image_singleton, he] at hq
  exact not_prime_xy hq

/-- Splitting with a nonzero parameter term once the crossing is excluded. -/
theorem normal_form_of_exclusion (hf : F - x * y ∈ m K ^ 3)
    (exclude : ∀ e : A K ≃ₐ[K] A K, e t = t → e F = x * y → False) :
    ∃ (e : A K ≃ₐ[K] A K) (h : PowerSeries K), e t = t ∧ h ≠ 0 ∧
      PowerSeries.X ^ 3 ∣ h ∧ e F = x * y + pureT h := by
  obtain ⟨a, ha, b, hb, h, hd, eq⟩ := splitting hf
  obtain ⟨e, ht, hx, hy⟩ := coordinates ha hb
  have he : e.symm F = x * y + pureT h := by
    apply e.injective
    rw [e.apply_symm_apply, map_add, map_mul, hx, hy, fixes_parameter_series e ht, eq]
  refine ⟨e.symm, h, e.symm_apply_eq.mpr ht.symm, ?_, hd, he⟩
  intro hz
  apply exclude e.symm (e.symm_apply_eq.mpr ht.symm)
  rw [he, hz, map_zero, add_zero]

/-- For an integral hypersurface the remaining one-variable series is nonzero. -/
theorem normal_form (hf : F - x * y ∈ m K ^ 3) (hp : (Ideal.span {F}).IsPrime) :
    ∃ (e : A K ≃ₐ[K] A K) (h : PowerSeries K), e t = t ∧ h ≠ 0 ∧
      PowerSeries.X ^ 3 ∣ h ∧ e F = x * y + pureT h := by
  exact normal_form_of_exclusion hf (exclude_of_prime hp)

private theorem scale {u : A K} (hu : IsUnit u) :
    ∃ e : A K ≃ₐ[K] A K, e t = t ∧ e x = u * x ∧ e y = y := by
  let v : Unit ⊕ Fin 2 → A K := Sum.elim (fun _ ↦ t) (fun i ↦ if i = 0 then u * x else y)
  have vx : v (.inr 0) = u * x := by simp [v]
  have vy : v (.inr 1) = y := by simp [v]
  have range : Set.range v = {t, u * x, y} := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      rcases i with ⟨⟩ | i
      · exact Or.inl rfl
      · fin_cases i
        · exact Or.inr (Or.inl vx)
        · exact Or.inr (Or.inr vy)
    · rintro (rfl | rfl | rfl)
      · exact ⟨.inl (), rfl⟩
      · exact ⟨_, vx⟩
      · exact ⟨_, vy⟩
  obtain ⟨e, hv⟩ := change_variables v (by
    rw [range, generators, Ideal.span_insert, Ideal.span_insert (u * x),
      Ideal.span_singleton_mul_left_unit hu, Ideal.span_insert t {x, y}, Ideal.span_insert x])
  exact ⟨e, hv (.inl ()), (hv (.inr 0)).trans vx, (hv (.inr 1)).trans vy⟩

/-- The completed hypersurface is of type A with index n - 1. -/
theorem typeA_of_exclusion (hf : F - x * y ∈ m K ^ 3)
    (exclude : ∀ e : A K ≃ₐ[K] A K, e t = t → e F = x * y → False) :
    ∃ n : ℕ, 3 ≤ n ∧ Nonempty ((A K ⧸ Ideal.span {F}) ≃ₐ[K]
      A K ⧸ Ideal.span {(x : A K) * y + t ^ n}) := by
  obtain ⟨e, h, ht, hn, hd, he⟩ := normal_form_of_exclusion hf exclude
  let n := h.order.toNat
  let u := pureT h.divXPowOrder
  have hu : IsUnit u := (PowerSeries.isUnit_divided_by_X_pow_order hn).map pureT
  have eq : pureT h = (t : A K) ^ n * u := by
    have h' := congrArg (pureT (K := K)) (PowerSeries.X_pow_order_mul_divXPowOrder (f := h))
    rw [map_mul, map_pow, pureT_X] at h'
    exact h'.symm
  obtain ⟨d, dt, dx, dy⟩ := scale hu
  have bound : 3 ≤ n := by
    obtain ⟨r, hr⟩ := hd
    have ho : (3 : ℕ∞) ≤ h.order := by
      rw [hr, PowerSeries.order_mul, PowerSeries.order_X_pow]
      exact le_self_add
    exact_mod_cast (ho.trans_eq (ENat.natCast_toNat
      (PowerSeries.order_finite_iff_ne_zero.mpr hn).ne).symm)
  refine ⟨n, bound, ⟨Ideal.quotientEquivAlg _ _ (e.trans d) ?_⟩⟩
  rw [Ideal.map_span, Set.image_singleton]
  change _ = Ideal.span {d (e F)}
  rw [he, map_add, map_mul, dx, dy, fixes_parameter_series d dt, eq, mul_assoc,
    mul_comm (t ^ n), ← mul_add, Ideal.span_singleton_mul_left_unit hu]

/-- The completed hypersurface is of type A with index n - 1. -/
theorem typeA (hf : F - x * y ∈ m K ^ 3) (hp : (Ideal.span {F}).IsPrime) :
    ∃ n : ℕ, 3 ≤ n ∧ Nonempty ((A K ⧸ Ideal.span {F}) ≃ₐ[K]
      A K ⧸ Ideal.span {(x : A K) * y + t ^ n}) := by
  exact typeA_of_exclusion hf (exclude_of_prime hp)

/-- Apply the normal form to the normalized equation from the completed presentation. -/
theorem presented_typeA {R : Type*} [CommRing R] [Algebra K R] [IsDomain R]
    (φ : A K →ₐ[K] R) (onto : Function.Surjective φ) {p : ℕ} (hp : 3 ≤ p)
    (f : MvPowerSeries (Fin 2) K) (r : A K)
    (ker : RingHom.ker φ = Ideal.span {includeFiber f + parameter ^ p * r})
    (quad : f - X 0 * X 1 ∈ maximalIdeal _ ^ 3) :
    ∃ n : ℕ, 3 ≤ n ∧ Nonempty (R ≃ₐ[K] A K ⧸ Ideal.span {(x : A K) * y + t ^ n}) := by
  have le : Ideal.map includeFiber (maximalIdeal (MvPowerSeries (Fin 2) K)) ≤ m K := by
    rw [maximalIdeal_eq_span_range_X, Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change includeFiber (X i) ∈ m K
    rw [includeFiber_X, m, maximalIdeal_eq_span_range_X]
    exact Ideal.subset_span ⟨_, rfl⟩
  have h : includeFiber (f - X 0 * X 1) ∈ m K ^ 3 := by
    apply Ideal.pow_right_mono le 3
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ quad
  rw [map_sub, map_mul, includeFiber_X, includeFiber_X] at h
  have hf : includeFiber f + parameter ^ p * r - x * y ∈ m K ^ 3 := by
    rw [add_sub_right_comm]
    exact Ideal.add_mem _ h (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hp
      (Ideal.pow_mem_pow t_mem p)))
  obtain ⟨n, hn, ⟨e⟩⟩ := typeA hf (by rw [← ker]; exact RingHom.ker_isPrime φ)
  exact ⟨n, hn, ⟨(Ideal.quotientKerAlgEquivOfSurjective onto).symm.trans
    ((Ideal.quotientEquivAlgOfEq K ker).trans e)⟩⟩

end Surfaces.Geonormal.Taylor.RankTwo
