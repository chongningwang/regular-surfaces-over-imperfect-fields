/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CyclicCover

/-! # Weight projections and the perfect pairing for a cyclic extension

Projection onto weight zero, followed by multiplication by powers of
the inverse generator, recovers all coordinates. The ordinary field
trace could vanish in this characteristic.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

namespace Twist

variable {E F : Type*} [Field E] [Field F] [Algebra E F] {p : ℕ} {z : F}

/-- Projection onto weight zero for a cyclic basis. -/
structure Projection (E : Type*) [Field E] {F : Type*} [Field F] [Algebra E F]
    (p : ℕ) (z : F) (π : F →ₗ[E] E) : Prop where
  one : π 1 = 1
  zero : ∀ i : ℕ, 0 < i → i < p → π (z ^ i) = 0
  expand : ∀ x : F, ∑ i ∈ Finset.range p,
    algebraMap E F (π (x / z ^ i)) * z ^ i = x

theorem projection (b : PowerBasis E F) (hd : b.dim = p) (nz : b.gen ≠ 0)
    {a : E} (eq : b.gen ^ p = algebraMap E F a) (hp : 0 < p) :
    ∃ π : F →ₗ[E] E, Projection E p b.gen π := by
  let o : Fin b.dim := ⟨0, hd.symm ▸ hp⟩
  let π := b.basis.coord o
  have one : π 1 = 1 := by
    have e : b.basis o = 1 := by rw [b.basis_eq_pow]; exact pow_zero _
    rw [← e, show π = _ from rfl, Module.Basis.coord_apply, b.basis.repr_self,
      Finsupp.single_eq_same]
  have zero (i : ℕ) (pos : 0 < i) (lt : i < p) : π (b.gen ^ i) = 0 := by
    let j : Fin b.dim := ⟨i, hd.symm ▸ lt⟩
    have ne : j ≠ o := fun h ↦ pos.ne' (congrArg Fin.val h)
    rw [← show b.basis j = b.gen ^ i from b.basis_eq_pow j]
    rw [show π = _ from rfl, Module.Basis.coord_apply, b.basis.repr_self,
      Finsupp.single_eq_of_ne ne.symm]
  have coord (i : Fin b.dim) (x : F) :
      π (x / b.gen ^ (i : ℕ)) = b.basis.repr x i := by
    let f := π.comp (LinearMap.mul E F (b.gen ^ (i : ℕ))⁻¹)
    have e : f = b.basis.coord i := by
      apply b.basis.ext
      intro j
      change π ((b.gen ^ (i : ℕ))⁻¹ * b.basis j) = b.basis.repr (b.basis j) i
      rw [← div_eq_inv_mul, b.basis.repr_self, Finsupp.single_apply, b.basis_eq_pow]
      split
      · subst j
        rw [div_self (pow_ne_zero _ nz), one]
      next ne =>
        have lo := i.isLt
        have hi := j.isLt
        have diff : (j : ℕ) ≠ (i : ℕ) := fun h ↦ ne (Fin.ext h)
        rcases lt_or_gt_of_ne diff with h | h
        · have na : a ≠ 0 := fun ha ↦ pow_ne_zero p nz (eq.trans (by rw [ha, map_zero]))
          apply mul_left_cancel₀ na
          rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, ← eq, ← mul_div_assoc, ← pow_add,
            div_eq_mul_inv, ← pow_sub₀ _ nz (show i.val ≤ p + j.val by omega), mul_zero]
          exact zero _ (by omega) (by omega)
        rw [div_eq_mul_inv, ← pow_sub₀ _ nz h.le]
        exact zero _ (by omega) (by omega)
    rw [div_eq_inv_mul]
    exact DFunLike.congr_fun e x
  refine ⟨π, one, zero, fun x ↦ ?_⟩
  rw [← hd, ← Fin.sum_univ_eq_sum_range]
  simp_rw [coord, ← Algebra.smul_def]
  simpa only [b.basis_eq_pow] using b.basis.sum_repr x

variable {π : F →ₗ[E] E} (h : Projection E p z π)

include h in
theorem Projection.dual [FiniteDimensional E F] :
    ∃ τ : (F →ₗ[E] E) ≃ₗ[E] F,
      (∀ (u : F) φ, τ (φ.comp (LinearMap.mul E _ u)) = u * τ φ) ∧
      ∀ φ (x : F), φ x = π (τ φ * x) := by
  let j : F →ₗ[E] F →ₗ[E] E := (π.compRight E).comp (LinearMap.mul E F)
  have inj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    by_contra ne
    have e : π (u * u⁻¹) = 0 := DFunLike.congr_fun hu u⁻¹
    rw [mul_inv_cancel₀ ne, h.one] at e
    exact one_ne_zero e
  let e := LinearEquiv.ofInjectiveOfFinrankEq j inj Subspace.dual_finrank_eq.symm
  refine ⟨e.symm, fun u φ ↦ e.injective ?_, fun φ x ↦ ?_⟩
  · rw [LinearEquiv.apply_symm_apply]
    obtain ⟨x, rfl⟩ := e.surjective φ
    rw [LinearEquiv.symm_apply_apply]
    ext y
    change π (x * (u * y)) = π (u * x * y)
    rw [mul_left_comm, mul_assoc]
  exact DFunLike.congr_fun (e.apply_symm_apply φ).symm x

end Twist

end Surfaces.Eff
