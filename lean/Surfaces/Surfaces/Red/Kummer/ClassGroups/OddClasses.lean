/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.ClassGroups.CurveNorm
public import Surfaces.Red.Kummer.Affine.OddPowers
public import Mathlib.RingTheory.DedekindDomain.Factorization

/-! # Odd powers and extension of ideal classes -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace Surfaces.Red.Kummer

universe u

variable {A B : Type u} [CommRing A] [CommRing B] [IsDedekindDomain A] [IsDedekindDomain B]

/-- Remove the common ideal factor, then use coprimality of the remaining powers. -/
theorem pair_power (x y : B) (n : ℕ) (h : (Ideal.span {x, y} : Ideal B) ≠ 0) :
    (Ideal.span {x, y} : Ideal B) ^ n = Ideal.span {x ^ n, y ^ n} := by
  rw [Ideal.span_insert] at h ⊢
  rw [Ideal.span_insert, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
  generalize Ideal.span {x} = I, Ideal.span {y} = J at h ⊢
  generalize he : I ⊔ J = D at h ⊢
  obtain ⟨U, hu⟩ := Ideal.dvd_iff_le.mpr (show I ≤ D from he ▸ le_sup_left)
  obtain ⟨V, hv⟩ := Ideal.dvd_iff_le.mpr (show J ≤ D from he ▸ le_sup_right)
  have unit : U ⊔ V = ⊤ := by
    rw [← Ideal.one_eq_top]
    apply mul_left_cancel₀ h
    rw [Ideal.mul_sup, ← hu, ← hv, he, mul_one]
  rw [hu, hv, mul_pow, mul_pow, ← Ideal.mul_sup, Ideal.pow_sup_pow_eq_top unit,
    ← Ideal.one_eq_top, mul_one]

/-- Odd powers on elements give odd powers on the class group. -/
theorem OddPowers.classes {f : A →+* B} (h : OddPowers f) (inj : Function.Injective f)
    (c : ClassGroup B) : ∃ n : ℕ, Odd n ∧ ∃ a, ClassGroup.map f inj a = c ^ n := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have nz := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  obtain ⟨y, he⟩ := IsDedekindDomain.exists_eq_span_pair hx nx
  obtain ⟨n, hn, ⟨a, ha⟩, b, hb⟩ := h.pair x y
  let J : Ideal A := Ideal.span {a, b}
  have eq : Ideal.map f J = (I : Ideal B) ^ n := by
    rw [he, pair_power _ _ _ (he ▸ nz)]
    simp [J, Ideal.map_span, ha, hb]
  have ne : J ≠ 0 := by
    intro h0
    rw [h0, Ideal.zero_eq_bot, Ideal.map_bot] at eq
    exact pow_ne_zero n nz eq.symm
  refine ⟨n, hn, ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero ne⟩, ?_⟩
  rw [ClassGroup.map_mk0, ← map_pow]
  exact congrArg ClassGroup.mk0 (Subtype.ext eq)

/-- Finiteness modulo squares ascends along injections satisfying the odd power
condition. No common exponent or module finiteness hypothesis is needed. -/
theorem OddPowers.finite_classes {f : A →+* B} (h : OddPowers f) (inj : Function.Injective f)
    (fin : Finite (ClassGroup A ⧸ (powMonoidHom (α := ClassGroup A) 2).range)) :
    Finite (ClassGroup B ⧸ (powMonoidHom (α := ClassGroup B) 2).range) := by
  let g := ClassGroup.map f inj
  obtain ⟨s, fs, rep⟩ := power_representatives 2 fin
  apply finite_squares_iff.mpr
  refine ⟨(fun a ↦ Additive.ofMul (g a)) '' s, fs.image _, fun x ↦ ?_⟩
  obtain ⟨n, hn, a, ha⟩ := h.classes inj x.toMul
  obtain ⟨m, hm⟩ := hn.exists_bit1
  obtain ⟨b, hb, c, hc⟩ := rep a
  have eq : x.toMul ^ n = g b * g c ^ 2 := by rw [← ha, hc, map_mul, map_pow]
  refine ⟨_, ⟨b, hb, rfl⟩, Additive.ofMul (g c / x.toMul ^ m), ?_⟩
  apply Additive.toMul.injective
  change x.toMul = g b * (g c / x.toMul ^ m) ^ 2
  rw [div_pow, ← mul_div_assoc, ← eq, hm, pow_add, pow_one, mul_comm 2 m,
    pow_mul, mul_comm, mul_div_cancel_right]

end Surfaces.Red.Kummer
