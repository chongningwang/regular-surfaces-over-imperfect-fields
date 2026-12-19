/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Frobenius.HeightOne
public import TauCeti.RingTheory.KrullDimension.Integral
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! # Local equations for p times a prime divisor in a height-one extension -/

public section

namespace Surfaces.Red.Frobenius

variable {A B : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
  [CommRing B] [IsDomain B] [Algebra A B] [Algebra.HasGoingDown A B]

/-- Given a uniformizer t at Q represented in B, produce an equation b supported on
V(Q) that agrees with t^p up to a unit at Q. The proof works for any nonzero t in Q.
The factor u is a unit after localization, even if it has other zeros on Spec B. -/
theorem HeightOne.localEquation {p : ℕ} (hp : 0 < p)
    (h : HeightOne p (algebraMap A B)) (Q : Ideal B) [Q.IsPrime] (height : Q.height = 1)
    (t : B) (ht : t ∈ Q) (ht0 : t ≠ 0) :
    ∃ b u : B, t ^ p = b * u ∧ u ∉ Q ∧
      ∀ R : Ideal B, R.IsPrime → (b ∈ R ↔ Q ≤ R) := by
  have := h.integral hp
  have hP : (Q.under A).height = 1 :=
    (Q.height_eq_height_under_of_isIntegral_of_hasGoingDown (R := A)).symm.trans height
  obtain ⟨a, ha, prime⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot
    (inferInstance : (Q.under A).IsPrime) ((Q.under A).ne_bot_of_height_eq_one hP)
  have span := (Q.under A).eq_span_singleton_of_height_eq_one hP ha prime
  obtain ⟨x, hx⟩ := h t
  have hx0 : x ≠ 0 := fun e ↦ pow_ne_zero p ht0 (hx.symm.trans (by rw [e, map_zero]))
  obtain ⟨c, eq, nd⟩ := (prime.finiteMultiplicity_iff_ne_zero.mpr hx0).exists_eq_pow_mul_and_not_dvd
  have out : algebraMap A B c ∉ Q := by
    change c ∉ Q.under A
    rw [span, Ideal.mem_span_singleton]
    exact nd
  rw [eq, map_mul, map_pow] at hx
  refine ⟨_, _, hx.symm, out, fun R hR ↦ ⟨fun hb z hz ↦ ?_, fun le ↦ le ?_⟩⟩
  · obtain ⟨y, hy⟩ := h z
    have mem : y ∈ Q.under A := by
      change algebraMap A B y ∈ Q
      rw [hy]
      exact Ideal.pow_mem_of_mem Q hz p hp
    rw [span, Ideal.mem_span_singleton] at mem
    apply hR.mem_of_pow_mem p
    rw [← hy]
    exact R.mem_of_dvd (map_dvd (algebraMap A B) mem) (hR.mem_of_pow_mem _ hb)
  · exact (Ideal.IsPrime.mem_or_mem (inferInstance : Q.IsPrime)
      (hx.symm ▸ Ideal.pow_mem_of_mem Q ht p hp)).resolve_right out

open scoped TensorProduct

omit [Algebra.HasGoingDown A B] in
/-- Affine form of condition (a) in §4. Present the reduction by a surjection
q with nil kernel. The embedding of fraction fields, going down and the local
equation in the integral closure are derived here. -/
theorem normalizedEquation {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra k A]
    {p : ℕ} [ExpChar k p] (hp : 0 < p) (roots : HeightOne p (algebraMap k K))
    (q : A ⊗[k] K →ₐ[A] B) (surj : Function.Surjective q)
    (nil : ∀ z, q z = 0 → IsNilpotent z)
    (Q : Ideal (integralClosure B (FractionRing B))) [Q.IsPrime] (height : Q.height = 1)
    (t : integralClosure B (FractionRing B)) (ht : t ∈ Q) (ht0 : t ≠ 0) :
    ∃ b u : integralClosure B (FractionRing B), t ^ p = b * u ∧ u ∉ Q ∧
      ∀ R : Ideal (integralClosure B (FractionRing B)), R.IsPrime → (b ∈ R ↔ Q ≤ R) := by
  have inj : Function.Injective (algebraMap A B) := by
    have inc : Function.Injective (algebraMap A (A ⊗[k] K)) :=
      Algebra.TensorProduct.includeLeft_injective (S := A) (algebraMap k K).injective
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨n, hn⟩ := nil (algebraMap A (A ⊗[k] K) a) ((q.commutes a).trans ha)
    exact IsReduced.eq_zero _ ⟨n, inc (by rw [map_pow, hn, map_zero])⟩
  have base : HeightOne p (algebraMap A B) := by
    intro z
    obtain ⟨x, rfl⟩ := surj z
    obtain ⟨a, ha⟩ := baseChange (A := A) roots x
    exact ⟨a, by rw [← q.commutes, ha, map_pow]⟩
  have incl : Function.Injective (algebraMap A (FractionRing B)) := by
    rw [IsScalarTower.algebraMap_eq A B (FractionRing B)]
    exact (IsFractionRing.injective B _).comp inj
  let j : FractionRing A →ₐ[A] FractionRing B :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId A (FractionRing B)) incl
  have one := heightOne_integralClosure j hp base
  have := one.integral hp
  have : Module.IsTorsionFree A (integralClosure B (FractionRing B)) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ eq ↦ incl (congrArg Subtype.val eq)
  exact one.localEquation hp Q height t ht ht0

omit [Algebra.HasGoingDown A B] in
/-- Apply normalizedEquation at a numerator of a local uniformizer. The resulting
principal ideal has precisely the localizations of p times Q in codimension one. -/
theorem primePower_of_equation {p : ℕ} (Q : Ideal B) [Q.IsPrime] (height : Q.height = 1)
    [IsDiscreteValuationRing (Localization.AtPrime Q)]
    (eqn : ∀ t : B, t ∈ Q → t ≠ 0 → ∃ b u : B, t ^ p = b * u ∧ u ∉ Q ∧
      ∀ R : Ideal B, R.IsPrime → (b ∈ R ↔ Q ≤ R)) :
    ∃ b : B, Ideal.span {algebraMap B (Localization.AtPrime Q) b} =
      IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ p ∧
      ∀ R : Ideal B, ∀ [R.IsPrime], R.height = 1 → R ≠ Q →
        IsUnit (algebraMap B (Localization.AtPrime R) b) := by
  let L := Localization.AtPrime Q
  obtain ⟨π, prime⟩ := IsDiscreteValuationRing.exists_irreducible L
  obtain ⟨⟨t, s⟩, ts⟩ := IsLocalization.surj Q.primeCompl π
  change π * algebraMap B L s.val = algebraMap B L t at ts
  have unit := (IsLocalization.AtPrime.isUnit_to_map_iff L Q s.val).mpr s.property
  have ht : t ∈ Q := by
    by_contra hn
    have hu := (IsLocalization.AtPrime.isUnit_to_map_iff L Q t).mpr hn
    rw [← ts] at hu
    exact prime.not_isUnit (isUnit_of_mul_isUnit_left hu)
  have ne : t ≠ 0 := fun e ↦ (mul_ne_zero prime.ne_zero unit.ne_zero)
    (ts.trans (by rw [e, map_zero]))
  obtain ⟨b, u, eq, out, support⟩ := eqn t ht ne
  refine ⟨b, ?_, fun R hR hr ne ↦ ?_⟩
  · have hu := (IsLocalization.AtPrime.isUnit_to_map_iff L Q u).mpr out
    rw [← Ideal.span_singleton_mul_right_unit hu, ← map_mul, ← eq, map_pow, ← ts,
      ← Ideal.span_singleton_pow, Ideal.span_singleton_mul_right_unit unit, prime.maximalIdeal_eq]
  · have : Q.FiniteHeight := ⟨Or.inr (by simp [height])⟩
    apply (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime R) R b).mpr
    intro mem
    exact ne (Q.eq_of_le_of_height_le ((support R hR).mp mem) (by rw [hr, height])).symm

end Surfaces.Red.Frobenius
