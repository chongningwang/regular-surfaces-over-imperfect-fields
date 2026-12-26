/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ChartLength
public import Mathlib.RingTheory.Artinian.Ring

/-! # Colength of the residual ideal at a point of the chart -/

public section

open IsLocalRing

namespace Surfaces.Eff.QuadraticTransform

variable {R B C : Type*} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]

private theorem length_tower (R C M : Type*) [CommRing R] [CommRing C] [Algebra R C]
    [AddCommGroup M] [Module R M] [Module C M] [IsScalarTower R C M] :
    Module.length C M ≤ Module.length R M := by
  have h := (⊤ : Submodule C M).length_le_length_restrictScalars R
  rwa [Submodule.restrictScalars_top, Module.length_top, Module.length_top] at h

local notation "φ" => algebraMap R B
local notation "ψ" => algebraMap B C
local notation "ρ" => algebraMap R C

/-- Every fraction modulo the localized ideal already comes from the chart
when the quotient on the chart is Artinian. -/
private theorem onto (S : Submonoid B) [IsLocalization S C] (J : Ideal B) (K : Ideal C)
    [IsArtinianRing (B ⧸ J)] (f : (B ⧸ J) →+* C ⧸ K)
    (hf : ∀ a, f (Ideal.Quotient.mk J a) = Ideal.Quotient.mk K (ψ a)) :
    Function.Surjective f := by
  intro a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq S a
  let q := Ideal.Quotient.mk J
  let p := Ideal.Quotient.mk K
  have unit : IsUnit (f (q s)) := by
    rw [hf]
    exact (IsLocalization.map_units C s).map p
  obtain ⟨n, z, e⟩ := IsArtinian.exists_pow_succ_smul_dvd (q s) (q b)
  simp only [smul_eq_mul, pow_succ, mul_assoc] at e
  apply_fun f at e
  rw [map_mul, map_mul, map_mul] at e
  have cancel : f (q s) * f z = f (q b) := by
    apply IsUnit.mul_left_cancel _ e
    rw [map_pow]; exact unit.pow n
  refine ⟨z, unit.mul_left_cancel ?_⟩
  rw [cancel, hf, hf, ← map_mul, IsLocalization.mk'_spec']

theorem localized_length_le (S : Submonoid B) [IsLocalization S C]
    {J : Ideal B} {K : Ideal C} (le : J ≤ K.comap ψ)
    (fin : Module.length R (B ⧸ J) < ⊤) :
    Module.length C (C ⧸ K) ≤ Module.length R (B ⧸ J) := by
  have art := (isFiniteLength_iff_isNoetherian_isArtinian.mp
    (Module.length_ne_top_iff.mp fin.ne)).2
  have : IsArtinianRing (B ⧸ J) := isArtinian_of_tower R art
  let g := (Ideal.Quotient.mkₐ R K).comp (IsScalarTower.toAlgHom R B C)
  let f := Ideal.Quotient.liftₐ J g (fun _ h ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (le h))
  exact (length_tower R C (C ⧸ K)).trans (Module.length_le_of_surjective f.toLinearMap
    (onto S J K f.toRingHom (fun _ ↦ rfl)))

/-- One point blowup strictly lowers the local colength on every chart
where the ratio of the two parameters generates the chart algebra. -/
theorem stalk_length_drop [IsLocalRing R] [IsNoetherianRing R] {I : Ideal R}
    [IsArtinianRing (R ⧸ I)] {x y : R} {t : B} {d : ℕ}
    (gen : maximalIdeal R = Ideal.span {x, y}) (chart : φ x * t = φ y)
    (mono : Algebra.adjoin R {t} = ⊤) (proper : I ≠ ⊤)
    (order : I ≤ maximalIdeal R ^ d) (maximal : ¬ I ≤ maximalIdeal R ^ (d + 1))
    (S : Submonoid B) [IsLocalization S C] :
    Module.length C (C ⧸ residual I (ρ x) d) < Module.length R (R ⧸ I) := by
  have drop := length_drop gen chart mono proper order maximal
  refine lt_of_le_of_lt (localized_length_le S ?_ (drop.trans_le le_top)) drop
  intro b hb
  apply mem_residual.mpr
  rw [IsScalarTower.algebraMap_apply R B C x, ← map_pow, ← map_mul]
  have h := Ideal.mem_map_of_mem ψ (mem_residual.mp hb)
  rwa [Ideal.map_map, ← IsScalarTower.algebraMap_eq R B C] at h

end Surfaces.Eff.QuadraticTransform
