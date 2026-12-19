/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CuspMarks

/-! # A local obstruction to regularity on a hypersurface
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Ideal IsLocalRing

/-- The converse to the hypersurface criterion used in RootRegular.
The ambient ring is localized at the inverse image prime. -/
theorem singular_equation {A : Type u} [CommRing A] [IsDomain A] [IsRegularRing A]
    {f : A} (P : Ideal (A ⧸ span {f})) [P.IsPrime] (nz : f ≠ 0)
    (sq : f ∈ (P.comap (Ideal.Quotient.mk _)) ^ 2) :
    ¬ IsRegularLocalRing (Localization.AtPrime P) := by
  let Q := P.comap (Ideal.Quotient.mk (span {f}))
  let B := Localization.AtPrime Q
  have ne := (map_ne_zero_iff (algebraMap A B)
    (IsLocalization.injective B Q.primeCompl_le_nonZeroDivisors)).mpr nz
  have m : algebraMap A B f ∈ maximalIdeal B := by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q]
    exact Ideal.pow_le_self (by decide : 2 ≠ 0) sq
  have m2 : algebraMap A B f ∈ maximalIdeal B ^ 2 := by
    have h : Q.map (algebraMap A B) ≤ maximalIdeal B :=
      Ideal.map_le_iff_le_comap.mpr fun x hx ↦
        (IsLocalization.AtPrime.to_map_mem_maximal_iff B Q x).mpr hx
    apply Ideal.pow_right_mono h 2
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ sq
  have idI : (span {f}).map (algebraMap A B) = span {algebraMap A B f} := by
    rw [Ideal.map_span, Set.image_singleton]
  have den : Algebra.algebraMapSubmonoid (A ⧸ span {f}) Q.primeCompl = P.primeCompl := by
    ext a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨fun ⟨_, hb, e⟩ ↦ e ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
  have : IsLocalization P.primeCompl (B ⧸ (span {f}).map (algebraMap A B)) :=
    den ▸ inferInstance
  intro h
  apply (TauCeti.IsRegularLocalRing.quotient_span_singleton_iff m ne).mp _ m2
  exact .of_ringEquiv ((IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P)
    (B ⧸ (span {f}).map (algebraMap A B))).toRingEquiv.trans
      (Ideal.quotientEquivAlgOfEq A idI).toRingEquiv)

/-- At a zero or for a Frobenius power the linear term of zⁿ vanishes. -/
@[expose] def Critical {k : Type u} [Field k] (n : ℕ) (x : k) : Prop :=
  1 < n ∧ (x = 0 ∨ CharP k n)

theorem Critical.square {k R : Type u} [Field k] [CommRing R] [Nontrivial R]
    {n : ℕ} {x : k} (c : Critical n x) (φ : k →+* R) (Q : Ideal R)
    {z : R} (h : z - φ x ∈ Q) : z ^ n - φ (x ^ n) ∈ Q ^ 2 := by
  obtain ⟨hn, h0⟩ := c
  have pos : 0 < n := Nat.zero_lt_of_lt hn
  have eq : z ^ n - φ (x ^ n) = (z - φ x) ^ n := by
    rcases h0 with rfl | good
    · rw [zero_pow pos.ne', map_zero, sub_zero, sub_zero]
    have := CharP.of_ringHom_of_ne_zero φ n pos.ne'
    have : Fact n.Prime := ⟨CharP.char_is_prime_of_two_le k n hn⟩
    rw [sub_pow_char, map_pow]
  rw [eq]
  exact Ideal.pow_le_pow_right (show 2 ≤ n from hn) (Ideal.pow_mem_pow h n)

end Surfaces.Eff
