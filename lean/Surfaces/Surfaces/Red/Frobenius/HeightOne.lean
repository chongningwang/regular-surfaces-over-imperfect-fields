/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Algebra

/-! # Height one after reduced base change and normalization -/

public section

open scoped TensorProduct

namespace Surfaces.Red.Frobenius

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Every p-th power upstairs comes from downstairs. -/
@[expose] def HeightOne (p : ℕ) (f : A →+* B) : Prop := ∀ b, ∃ a, f a = b ^ p

theorem baseChange {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra k A]
    {p : ℕ} [ExpChar k p] (height : HeightOne p (algebraMap k K)) :
    HeightOne p (algebraMap A (A ⊗[k] K)) := by
  intro z
  rcases subsingleton_or_nontrivial (A ⊗[k] K) with _ | _
  · exact ⟨0, Subsingleton.elim _ _⟩
  have := expChar_of_injective_algebraMap (algebraMap k (A ⊗[k] K)).injective p
  induction z using TensorProduct.inductionOn with
  | tmul a t =>
    obtain ⟨c, hc⟩ := height t
    refine ⟨c • a ^ p, ?_⟩
    change (c • a ^ p) ⊗ₜ[k] (1 : K) = _
    rw [Algebra.TensorProduct.tmul_pow, ← hc, TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, add_pow_expChar]⟩

/-- In particular this applies to passage to the reduced ring. -/
theorem HeightOne.quotient {p : ℕ} {f : A →+* B} (h : HeightOne p f) (I : Ideal B) :
    HeightOne p ((Ideal.Quotient.mk I).comp f) := by
  intro z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, ha⟩ := h b
  exact ⟨a, by rw [RingHom.comp_apply, ha, map_pow]⟩

section Normalization

variable [Algebra A B]
  {F L : Type*} [Field F] [Field L] [Algebra A F] [IsFractionRing A F]
  [Algebra B L] [IsFractionRing B L] [Algebra A L] [IsScalarTower A B L]
  (j : F →ₐ[A] L) {p : ℕ}

omit [IsFractionRing A F] in
/-- Height one passes to fractions. -/
theorem fraction (h : HeightOne p (algebraMap A B)) (z : L) : ∃ y, j y = z ^ p := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective B z
  obtain ⟨u, hu⟩ := h a
  obtain ⟨v, hv⟩ := h b
  refine ⟨algebraMap A F u / algebraMap A F v, ?_⟩
  rw [map_div₀, j.commutes, j.commutes, IsScalarTower.algebraMap_apply A B L,
    IsScalarTower.algebraMap_apply A B L, hu, hv, map_pow, map_pow, div_pow]

/-- Normality downstairs puts the descended p-th power in the ring itself. -/
theorem descend_integral [IsIntegrallyClosed A] (z : L) (hz : IsIntegral A z)
    (power : ∃ y, j y = z ^ p) : ∃ a, algebraMap A L a = z ^ p := by
  obtain ⟨y, hy⟩ := power
  have hi : IsIntegral A y := (isIntegral_algHom_iff j j.injective).mp (hy.symm ▸ hz.pow p)
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨a, by rw [← j.commutes, ha, hy]⟩

/-- A positive exponent automatically makes the extension integral. -/
theorem HeightOne.integral (hp : 0 < p) (h : HeightOne p (algebraMap A B)) :
    Algebra.IsIntegral A B := by
  constructor
  intro b
  obtain ⟨a, ha⟩ := h b
  exact IsIntegral.of_pow hp (ha ▸ (isIntegral_algebraMap (R := A) (A := B) (x := a)))

include j in
/-- For an integral extension B/A of height one with normal base A, the normalization
of B in its own function field still has height one over A. -/
theorem normalization [IsIntegrallyClosed A] (hp : 0 < p)
    (h : HeightOne p (algebraMap A B)) (z : L) (hz : IsIntegral B z) :
    ∃ a, algebraMap A L a = z ^ p := by
  have := h.integral hp
  exact descend_integral j z (isIntegral_trans z hz) (fraction j h z)

include j in
/-- The inclusion of the base into the actual integral closure has height one. -/
theorem heightOne_integralClosure [IsIntegrallyClosed A] (hp : 0 < p)
    (h : HeightOne p (algebraMap A B)) :
    HeightOne p (algebraMap A (integralClosure B L)) := by
  intro z
  obtain ⟨a, ha⟩ := normalization j hp h z.val z.property
  exact ⟨a, Subtype.ext ha⟩

end Normalization

/-- Ramification index at a height-one point. Take order upstairs of a uniformizer
to the p-th power, and use compatibility of normalized orders with pullback. -/
theorem ramification_dvd {p e : ℕ} {f : A →+* B} (h : HeightOne p f)
    (v : A → ℕ) (w : B → ℕ) (compat : ∀ a, w (f a) = e * v a)
    (t : B) (uniformizer : w (t ^ p) = p) : e ∣ p := by
  obtain ⟨a, ha⟩ := h t
  exact ⟨v a, by rw [← compat, ha, uniformizer]⟩

end Surfaces.Red.Frobenius
