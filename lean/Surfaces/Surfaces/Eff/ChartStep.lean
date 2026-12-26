/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteColength

/-! # Finite branching and a decreasing measure for point blowups -/

public section

open IsLocalRing

namespace Surfaces.Eff.QuadraticTransform

variable {R : Type*} [CommRing R]

/-- A bound for the residual colength, with the principal factor left free. -/
@[expose] def Bound (I : Ideal R) (n : ℕ) : Prop :=
  ∃ a : R, ∃ J : Ideal R, I = Ideal.span {a} * J ∧ Module.length R (R ⧸ J) ≤ n

theorem Bound.zero {I : Ideal R} (h : Bound I 0) : I.IsPrincipal := by
  obtain ⟨a, J, eq, len⟩ := h
  have ss := Module.length_eq_zero_iff.mp (bot_unique len)
  have e : J = ⊤ := not_not.mp fun ne ↦
    (not_nontrivial_iff_subsingleton.mpr ss) (Ideal.Quotient.nontrivial_iff.mpr ne)
  rw [eq, e, Ideal.mul_top]
  infer_instance

theorem bounded [IsRegularLocalRing R] (dim : ringKrullDim R ≤ 2)
    (I : Ideal R) (nz : I ≠ ⊥) : ∃ n, Bound I n := by
  obtain ⟨a, J, eq, art⟩ := finite_colength_factor dim I nz
  have : IsArtinian R (R ⧸ J) := isArtinian_of_surjective_algebraMap
    (R := R ⧸ J) (S := R) Ideal.Quotient.mk_surjective
  exact ⟨_, a, J, eq, (ENat.natCast_toNat (Module.length_ne_top (R := R) (M := R ⧸ J))).ge⟩

private theorem finite_support (J : Ideal R) [IsArtinianRing (R ⧸ J)] :
    (PrimeSpectrum.zeroLocus (J : Set R)).Finite ∧
      ∀ p ∈ PrimeSpectrum.zeroLocus (J : Set R), IsClosed ({p} : Set (PrimeSpectrum R)) := by
  have e := range_comap_of_surjective _ (Ideal.Quotient.mk J)
    Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker] at e
  rw [← e]
  refine ⟨Set.finite_range _, ?_⟩
  rintro _ ⟨p, rfl⟩
  rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective (K := p.asIdeal)

variable [IsLocalRing R] [IsNoetherianRing R] {I : Ideal R} {n : ℕ}

/-- At a nonprincipal point of bound n+1, each chart has only finitely many
possible new base points. The bound at every new point is at most n. -/
theorem Bound.chart (h : Bound I (n + 1)) (nz : I ≠ ⊥) (bad : ¬ I.IsPrincipal)
    {x y : R} (gen : maximalIdeal R = Ideal.span {x, y}) :
    ∃ T : Set (PrimeSpectrum (Chart x)), T.Finite ∧ (∀ p ∈ T, IsClosed {p}) ∧
      (∀ p ∈ T, algebraMap R (Chart x) x ∈ p.asIdeal) ∧
      ∀ p : PrimeSpectrum (Chart x),
        let A := Localization.AtPrime p.asIdeal
        let L := (I.map (algebraMap R (Chart x))).map (algebraMap (Chart x) A)
        Bound (R := A) L n ∧ (p ∉ T → L.IsPrincipal) := by
  obtain ⟨a, J, eq, len⟩ := h
  have proper : J ≠ ⊤ := by
    intro e
    apply bad
    rw [eq, e, Ideal.mul_top]
    infer_instance
  have ne : J ≠ ⊥ := by
    rintro rfl
    apply nz
    rw [eq, Ideal.mul_bot]
  have fin := Module.length_ne_top_iff.mp (lt_of_le_of_lt len (ENat.natCast_lt_top _)).ne
  have : IsArtinianRing (R ⧸ J) :=
    isArtinian_of_tower R (isFiniteLength_iff_isNoetherian_isArtinian.mp fin).2
  obtain ⟨d, -, order, maximal⟩ := exists_order proper ne
  obtain ⟨t, rel, mono⟩ := chart_generator gen
  let B := Chart x
  let u := algebraMap R B
  let K := residual J (u x) d
  have drop : Module.length R (B ⧸ K) < Module.length R (R ⧸ J) :=
    length_drop gen rel mono proper order maximal
  have art := isFiniteLength_iff_isNoetherian_isArtinian.mp
    (Module.length_ne_top_iff.mp (drop.trans_le le_top).ne)
  have : IsArtinianRing (B ⧸ K) := isArtinian_of_tower R art.2
  obtain ⟨finite, closed⟩ := finite_support K
  refine ⟨_, finite, closed, ?_, fun p ↦ ?_⟩
  · intro p hp
    obtain ⟨k, hk⟩ := exists_maximalIdeal_pow_le_of_isArtinianRing_quotient J
    have hx : x ∈ maximalIdeal R := gen.symm ▸ Ideal.subset_span (by simp)
    apply p.isPrime.mem_of_pow_mem k
    apply hp
    apply mem_residual.mpr
    rw [← map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hk (Ideal.pow_mem_pow hx k)))
  let A := Localization.AtPrime p.asIdeal
  let v := algebraMap B A
  have l := localized_length_le p.asIdeal.primeCompl (C := A)
    (Ideal.le_comap_map (f := v) (I := K)) (drop.trans_le le_top)
  rw [Nat.cast_succ, ← Order.succ_eq_add_one] at len
  have ell := Order.le_of_lt_succ (a := _) (b := (n : ℕ∞)) (l.trans_lt (drop.trans_le len))
  have e : (I.map u).map v = Ideal.span {v (u a * u x ^ d)} * K.map v := by
    rw [eq, Ideal.map_mul, Ideal.map_span, Set.image_singleton, factor gen rel order,
      ← mul_assoc, Ideal.span_singleton_mul_span_singleton, Ideal.map_mul, Ideal.map_span,
      Set.image_singleton]
  change Bound ((I.map u).map v) n ∧ _
  refine ⟨⟨_, _, e, ell⟩, fun out ↦ ?_⟩
  change ((I.map u).map v).IsPrincipal
  have top : K.map v = ⊤ := IsLocalization.AtPrime.map_eq_top_of_not_le A (p := p.asIdeal) out
  rw [e, top, Ideal.mul_top]
  infer_instance

end Surfaces.Eff.QuadraticTransform
