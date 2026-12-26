/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ChartLocalization
public import TauCeti.RingTheory.Ideal.AffineBlowup
public import Mathlib.RingTheory.Filtration

/-! # One step of principalization on the two standard charts -/

public section

open IsLocalRing TauCeti.Localization

namespace Surfaces.Eff.QuadraticTransform

variable {R : Type*} [CommRing R] [IsLocalRing R] {x y : R} {I : Ideal R}

local notation "𝔪" => maximalIdeal R

/-- Coordinate ring of the x-chart of the point blowup. -/
noncomputable abbrev Chart (x : R) := (maximalIdeal R).affineBlowup x (Localization.Away x)

theorem chart_generator (gen : 𝔪 = Ideal.span {x, y}) :
    ∃ t : Chart x, algebraMap R (Chart x) x * t = algebraMap R (Chart x) y ∧
      Algebra.adjoin R {t} = ⊤ := by
  have hy : y ∈ 𝔪 := gen.symm ▸ Ideal.subset_span (by simp)
  let t : Chart x := ⟨divBy y x, Ideal.divBy_mem_affineBlowup hy⟩
  refine ⟨t, ?_, ?_⟩
  · ext
    simp [t]
  apply Subalgebra.map_injective (f := (Chart x).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Set.image_singleton, Algebra.map_top, Subalgebra.range_val]
  change Algebra.adjoin R {(divBy y x : Localization.Away x)} =
    (maximalIdeal R).affineBlowup x (Localization.Away x)
  rw [Ideal.affineBlowup_eq_adjoin_of_span_eq gen.symm, Set.image_insert_eq,
    Set.image_singleton, divBy_self]
  exact le_antisymm (Algebra.adjoin_mono (Set.subset_insert _ _))
    (Algebra.adjoin_le_iff.mpr (Set.insert_subset (one_mem _) Algebra.subset_adjoin))

variable [IsNoetherianRing R]

theorem exists_order (proper : I ≠ ⊤) (nz : I ≠ ⊥) :
    ∃ d : ℕ, 0 < d ∧ I ≤ 𝔪 ^ d ∧ ¬ I ≤ 𝔪 ^ (d + 1) := by
  classical
  have ex : ∃ n : ℕ, ¬ I ≤ 𝔪 ^ n := by
    by_contra! h
    exact nz (eq_bot_iff.mpr ((le_iInf h).trans
      (Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) Ideal.IsPrime.ne_top').le))
  have one : 1 < Nat.find ex := by
    by_contra! le
    apply Nat.find_spec ex
    exact (le_maximalIdeal proper).trans
      ((pow_one (maximalIdeal R)).symm.le.trans (Ideal.pow_le_pow_right le))
  refine ⟨Nat.find ex - 1, by omega, ?_, ?_⟩
  · exact not_not.mp (Nat.find_min ex (by omega : Nat.find ex - 1 < Nat.find ex))
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)]
    exact Nat.find_spec ex

variable {C : Type*} [CommRing C] [Algebra R C]

local notation "ρ" => algebraMap R C

omit [IsNoetherianRing R] in
theorem factor {d : ℕ} (gen : 𝔪 = Ideal.span {x, y}) {t : C} (chart : ρ x * t = ρ y)
    (order : I ≤ 𝔪 ^ d) :
    I.map ρ = Ideal.span {ρ x ^ d} * residual I (ρ x) d := by
  have le : (maximalIdeal R).map ρ ≤ Ideal.span {ρ x} := by
    rw [gen, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, Ideal.span_le]
    exact Set.insert_subset (Ideal.subset_span (by simp))
      (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr ⟨t, chart.symm⟩))
  have bound : I.map ρ ≤ Ideal.span {ρ x ^ d} := by
    rw [← Ideal.span_singleton_pow]
    have h := Ideal.map_mono (f := ρ) order
    rw [Ideal.map_pow] at h
    exact h.trans (pow_le_pow_left' le d)
  apply le_antisymm
  · intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (bound ha)
    exact Ideal.mem_span_singleton_mul.mpr ⟨b, mem_residual.mpr (by rwa [mul_comm]), rfl⟩
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Ideal.mem_span_singleton_mul.mp ha
  rw [mul_comm]
  exact mem_residual.mp hb

/-- On each standard chart and at every localization of it, the total transform
is a principal ideal times a residual ideal of strictly smaller finite colength.
The same d works for both orders of the parameters. -/
theorem step [IsArtinianRing (R ⧸ I)] (proper : I ≠ ⊤) (nz : I ≠ ⊥) :
    ∃ d : ℕ, 0 < d ∧ ∀ x y : R, 𝔪 = Ideal.span {x, y} →
      ∀ (C : Type*) [CommRing C] [Algebra R C] [Algebra (Chart x) C]
        [IsScalarTower R (Chart x) C] (S : Submonoid (Chart x)) [IsLocalization S C],
        ∃ J : Ideal C, I.map (algebraMap R C) =
          Ideal.span {algebraMap R C x ^ d} * J ∧ IsArtinianRing (C ⧸ J) ∧
          Module.length C (C ⧸ J) < Module.length R (R ⧸ I) := by
  obtain ⟨d, hd, order, maximal⟩ := exists_order proper nz
  refine ⟨d, hd, ?_⟩
  intro x y gen A _ _ _ _ S _
  obtain ⟨t, chart, mono⟩ := chart_generator gen
  have e : algebraMap R A x * algebraMap (Chart x) A t = algebraMap R A y := by
    rw [IsScalarTower.algebraMap_apply R (Chart x) A x, ← map_mul, chart,
      ← IsScalarTower.algebraMap_apply]
  have drop := stalk_length_drop (C := A) gen chart mono proper order maximal S
  have art := (isFiniteLength_iff_isNoetherian_isArtinian.mp
    (Module.length_ne_top_iff.mp (drop.trans_le le_top).ne)).2
  exact ⟨_, factor gen e order, isArtinian_of_tower A art, drop⟩

end Surfaces.Eff.QuadraticTransform
