/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FixedDualAction
public import Surfaces.Eff.PreservesDual
public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange

/-! # Perfect forms and affine changes of split coordinates -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct

namespace Surfaces.Eff.FixedDual

universe u

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

/-- The multiplication pairing identifies the algebra with its dual. -/
def Perfect (φ : B →ₗ[R] R) : Prop :=
  Function.Bijective ((LinearMap.mul R B).compr₂ φ)

section

attribute [local instance low] Coextension.action

/-- The trivialization of the relative dual defined by a perfect form. -/
def Perfect.generator {φ : B →ₗ[R] R} (hf : Perfect φ) : B ≃ₗ[B] (B →ₗ[R] R) := by
  let g : B →ₗ[B] (B →ₗ[R] R) := (LinearMap.id : B →ₗ[B] B).smulRight φ
  have he : ⇑g = ⇑((LinearMap.mul R B).compr₂ φ) := by
    funext b
    ext x
    change φ (x * b) = φ (b * x)
    rw [mul_comm]
  exact LinearEquiv.ofBijective g (by rw [he]; exact hf)

theorem Perfect.generator_apply {φ : B →ₗ[R] R} (hf : Perfect φ) (b : B) :
    hf.generator b = b • φ := rfl

end

/-- The adjoint is a left inverse. Surjective endomorphisms of finite modules
over commutative rings are injective, so it is also a right inverse. -/
theorem bijective [Module.Finite R B] {φ : B →ₗ[R] R} (hf : Perfect φ)
    (g : B →ₐ[R] B) (hg : ∀ b, φ (g b) = φ b) : Function.Bijective g := by
  let e := LinearEquiv.ofBijective ((LinearMap.mul R B).compr₂ φ) hf
  let l := e.symm.toLinearMap.comp (g.toLinearMap.dualMap.comp e.toLinearMap)
  have h : Function.LeftInverse l g := by
    intro b
    apply e.symm_apply_eq.mpr
    ext x
    change φ (g b * g x) = φ (b * x)
    rw [← map_mul, hg]
  exact ⟨h.injective, fun b ↦ ⟨l b,
    OrzechProperty.injective_of_surjective_endomorphism l h.surjective (h (l b))⟩⟩

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] [Algebra k R]

/-- The extended functional with its full linearity over the test algebra. -/
def form (R : Type u) [CommRing R] [Algebra k R] (f : A →ₗ[k] k) :
    R ⊗[k] A →ₗ[R] R where
  toFun := extendForm R f
  map_add' := map_add _
  map_smul' r z := by
    rw [Algebra.smul_def]
    exact extendForm_left f r z

theorem perfect_form (R : Type u) [CommRing R] [Algebra k R] [Module.Finite k A]
    {f : A →ₗ[k] k} (hf : f.IsFrobeniusFunctional) : Perfect (form R f) := by
  unfold Perfect
  have he : (LinearMap.mul R (R ⊗[k] A)).compr₂ (form R f) =
      LinearMap.baseChangePairing R ((LinearMap.mul k A).compr₂ f) := by
    refine TensorProduct.AlgebraTensorModule.ext fun r a ↦ ?_
    refine TensorProduct.AlgebraTensorModule.ext fun s b ↦ ?_
    rw [LinearMap.baseChangePairing_tmul_tmul]
    change extendForm R f ((r ⊗ₜ[k] a) * (s ⊗ₜ[k] b)) = r * s * algebraMap k R (f (a * b))
    rw [Algebra.TensorProduct.tmul_mul_tmul, extendForm_simple, Algebra.smul_def, mul_comm]
  rw [he]
  exact LinearMap.bijective_baseChangePairing R _
    (LinearMap.isFrobeniusFunctional_iff_bijective.mp hf)

theorem lift_preserving [Module.Finite k A] {f : A →ₗ[k] k}
    (hf : f.IsFrobeniusFunctional) {p : WithConv (A →ₐ[k] R ⊗[k] A)}
    (hp : PreservesForm f p) :
    ∃ σ : R ⊗[k] A ≃ₐ[R] R ⊗[k] A, (∀ a, σ (1 ⊗ₜ[k] a) = p.ofConv a) ∧
      pull σ (form R f) = form R f := by
  let g : R ⊗[k] A →ₐ[R] R ⊗[k] A :=
    Algebra.TensorProduct.lift (Algebra.ofId R _) p.ofConv (fun _ _ ↦ Commute.all _ _)
  have hm (r : R) (a : A) : g (r ⊗ₜ[k] a) = (r ⊗ₜ[k] 1) * p.ofConv a := rfl
  have h (z) : form R f (g z) = form R f z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | tmul r a =>
      rw [hm]
      change extendForm R f _ = extendForm R f _
      rw [extendForm_left, hp a, extendForm_simple, mul_smul_comm, mul_one]
  let σ := AlgEquiv.ofBijective g (bijective (perfect_form R hf) g h)
  refine ⟨σ, fun a ↦ ?_, (unique σ _ _ h).symm⟩
  change g (1 ⊗ₜ[k] a) = p.ofConv a
  rw [hm, ← Algebra.TensorProduct.one_def, one_mul]

end Surfaces.Eff.FixedDual
