/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Normalized

/-! # The rational dual and local generators of the inverse different -/

public section
noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Canonical

universe u

variable {E L ι : Type*} [Field E] [Field L] [Algebra E L]

/-- A nonzero functional generates the rational dual over L, even for an
inseparable extension where the field trace vanishes. -/
theorem dual_frame (E L : Type*) [Field E] [Field L] [Algebra E L] [FiniteDimensional E L] :
    ∃ τ : (L →ₗ[E] E) ≃ₗ[E] L, ∀ (z : L) φ, τ (φ.comp (LinearMap.mul E _ z)) = z * τ φ := by
  obtain ⟨ell, h⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero : (1 : L) ≠ 0)
  let j : L →ₗ[E] L →ₗ[E] E := (ell.compRight E).comp (LinearMap.mul E L)
  have inj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    by_contra ne
    have e : ell (z * z⁻¹) = 0 := DFunLike.congr_fun hz z⁻¹
    rw [mul_inv_cancel₀ ne, h] at e
    exact one_ne_zero e
  let e := LinearEquiv.ofInjectiveOfFinrankEq j inj Subspace.dual_finrank_eq.symm
  refine ⟨e.symm, fun z φ ↦ e.injective ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  obtain ⟨x, rfl⟩ := e.surjective φ
  rw [LinearEquiv.symm_apply_apply]
  ext y
  change ell (x * (z * y)) = ell (z * x * y)
  rw [mul_left_comm, mul_assoc]

theorem dual_bound [Finite ι] {B : Subring L} (b : Module.Basis ι E L)
    (reg : ∀ i, b i ∈ B) (τ : (L →ₗ[E] E) ≃ₗ[E] L) {g : L}
    (bounds : ∀ i, g * τ (b.coord i) ∈ B) {φ : L →ₗ[E] E} (h : IntegralDual B φ) :
    g * τ φ ∈ B := by
  classical
  let _ := Fintype.ofFinite ι
  have e : (∑ i, φ (b i) • b.coord i) = φ := by
    apply b.ext
    intro i
    simp
  have ev := congrArg τ e
  rw [map_sum] at ev
  rw [← ev, Finset.mul_sum]
  apply B.sum_mem
  intro i _
  rw [map_smul, mul_smul_comm, Algebra.smul_def]
  exact B.mul_mem (h _ (reg i)) (bounds i)

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] [IsNormalScheme Y]
  [Algebra E Y.functionField]

/-- A coordinate of least valuation generates the local dual. -/
theorem local_frame [Finite ι] [Nonempty ι] (t : CodimensionOnePoint Y)
    (τ : (Y.functionField →ₗ[E] E) ≃ₗ[E] Y.functionField)
    (action : ∀ (z : Y.functionField) φ, τ (φ.comp (LinearMap.mul E _ z)) = z * τ φ)
    (b : Module.Basis ι E Y.functionField) (reg : ∀ i, b i ∈ localRing t)
    (coord : ∀ i, IntegralDual (localRing t) (b.coord i)) :
    ∃ g : Y.functionField, g ≠ 0 ∧
      ∀ φ, IntegralDual (localRing t) φ ↔ g * τ φ ∈ localRing t := by
  classical
  let _ := Fintype.ofFinite ι
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  have nz (i) : τ (b.coord i) ≠ 0 := by
    rw [map_ne_zero_iff _ τ.injective]
    intro eq
    have e := DFunLike.congr_fun eq (b i)
    simp at e
  obtain ⟨i, _, low⟩ := Finset.exists_min_image Finset.univ
    (fun i ↦ Y.ord (τ (b.coord i)) (t : Y)) Finset.univ_nonempty
  let g := (τ (b.coord i))⁻¹
  have bounds (j) : g * τ (b.coord j) ∈ localRing t := by
    apply Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg
    rw [show g = _ from rfl, ← div_eq_inv_mul, Scheme.ord_div _ (nz j) (nz i)]
    exact sub_nonneg.mpr (low j (Finset.mem_univ _))
  refine ⟨g, inv_ne_zero (nz i), fun φ ↦ ⟨dual_bound b reg τ bounds, fun h ↦ ?_⟩⟩
  have eq : φ = (b.coord i).comp (LinearMap.mul E _ (g * τ φ)) := by
    apply τ.injective
    rw [action, mul_right_comm, show g = _ from rfl, inv_mul_cancel₀ (nz i), one_mul]
  rw [eq]
  exact fun z hz ↦ coord i _ ((localRing t).mul_mem h hz)

end Surfaces.Red.Canonical
