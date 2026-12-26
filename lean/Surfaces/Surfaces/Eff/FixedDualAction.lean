/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Surfaces.Eff.CoextensionLaws

/-! # Transport of finite duals over a fixed base -/

@[expose] public noncomputable section

open scoped TensorProduct

namespace Surfaces.Eff.FixedDual

universe u

variable {R B M : Type u} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup M] [Module R M]

/-- Pull back a dual element along the coordinate automorphism. -/
def pull (σ : B ≃ₐ[R] B) : (B →ₗ[R] M) ≃ₗ[R] (B →ₗ[R] M) :=
  σ.toLinearEquiv.arrowCongr (LinearEquiv.refl R M)

variable (σ τ : B ≃ₐ[R] B) (φ : B →ₗ[R] M)

theorem pull_apply (b : B) : pull σ φ b = φ (σ.symm b) := rfl

theorem pairing (b : B) : pull σ φ (σ b) = φ b := by
  rw [pull_apply, AlgEquiv.symm_apply_apply]

theorem unique (ψ : B →ₗ[R] M) (h : ∀ b, ψ (σ b) = φ b) : ψ = pull σ φ := by
  ext b
  obtain ⟨b, rfl⟩ := σ.surjective b
  rw [pairing, h]

theorem refl : pull (AlgEquiv.refl : B ≃ₐ[R] B) φ = φ := rfl

theorem trans : pull (σ.trans τ) φ = pull τ (pull σ φ) := rfl

theorem counit : Coextension.counit R B M (pull σ φ) = Coextension.counit R B M φ := by
  change φ (σ.symm 1) = φ 1
  rw [map_one]

/-- Fixed coefficients give the trivial action on the second tensor factor. -/
theorem tensor_pull (z : Module.Dual R B ⊗[R] M) :
    dualTensorHom R B M ((pull σ).toLinearMap.rTensor M z) =
      pull σ (dualTensorHom R B M z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul f m =>
    rw [LinearMap.rTensor_tmul]
    apply unique
    intro b
    change pull σ f (σ b) • m = f b • m
    rw [pairing]

attribute [local instance low] Coextension.action

theorem pull_smul (b : B) : pull σ (b • φ) = σ b • pull σ φ := by
  ext x
  rw [pull_apply, Coextension.action_apply, Coextension.action_apply, pull_apply,
    map_mul σ.symm, AlgEquiv.symm_apply_apply]

theorem equivariant_iff :
    (∀ b : B, pull σ (b • φ) = σ b • φ) ↔ pull σ φ = φ := by
  constructor
  · intro h
    simpa only [one_smul, map_one] using h 1
  · intro h b
    rw [pull_smul, h]

/-- Scalar extension intertwines the two transport maps even before
the comparison is known to be invertible. -/
theorem compare_pull {S : Type u} [CommRing S] [Algebra R S]
    (z : S ⊗[R] (B →ₗ[R] M)) :
    Coextension.compare R B S M ((pull σ).toLinearMap.baseChange S z) =
      pull (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) σ)
        (Coextension.compare R B S M z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul s ψ =>
    rw [LinearMap.baseChange_tmul]
    apply unique
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | tmul t b =>
      change Coextension.compare R B S M (s ⊗ₜ[R] pull σ ψ) (t ⊗ₜ[R] σ b) = _
      rw [Coextension.compare_apply, Coextension.compare_apply, pairing]

end Surfaces.Eff.FixedDual
