/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Integral

/-! # Translation invariance after arbitrary base change

We test preservation of a functional on the universal point over
R ⊗ A. Either side can be translated by an arbitrary R-valued point.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open WithConv
open scoped TensorProduct Coalgebra

variable {k A R : Type u} [Field k] [CommRing A] [CommRing R] [Algebra k R]

noncomputable section

section

variable [Algebra k A]

/-- Scalar extension of a linear form with values in the coefficient algebra. -/
@[expose] def extendForm (R : Type u) [CommRing R] [Algebra k R] (f : A →ₗ[k] k) :
    R ⊗[k] A →ₗ[k] R :=
  (TensorProduct.rid k R).toLinearMap.comp (f.lTensor R)

@[simp] theorem extendForm_simple (f : A →ₗ[k] k) (r : R) (a : A) :
    extendForm R f (r ⊗ₜ[k] a) = f a • r := by
  simp [extendForm]

theorem extendForm_left (f : A →ₗ[k] k) (r : R) (z : R ⊗[k] A) :
    extendForm R f ((r ⊗ₜ[k] 1) * z) = r * extendForm R f z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [mul_add, map_add, ha, hb]
  | tmul a b => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, extendForm_simple,
      extendForm_simple, mul_smul_comm]

variable {f : A →ₗ[k] k}

/-- A change of coordinates preserves the extended form. -/
@[expose] def PreservesForm (f : A →ₗ[k] k) (p : WithConv (A →ₐ[k] R ⊗[k] A)) : Prop :=
  ∀ a, extendForm R f (p.ofConv a) = f a • (1 : R)

@[expose] def constantPoint (s : WithConv (A →ₐ[k] R)) :
    WithConv (A →ₐ[k] R ⊗[k] A) :=
  toConv (Algebra.TensorProduct.includeLeft.comp s.ofConv)

end

variable [HopfAlgebra k A] {f : A →ₗ[k] k}

namespace PreservesForm

theorem universal (f : A →ₗ[k] k) :
    PreservesForm f (toConv (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A)) := by
  exact fun a ↦ extendForm_simple _ _ _

variable {p : WithConv (A →ₐ[k] R ⊗[k] A)}

theorem mul_left (h : PreservesForm f p) (l : f.IsLeftInvariantIntegral)
    (s : WithConv (A →ₐ[k] R)) : PreservesForm f (constantPoint s * p) := by
  intro a
  let r := ℛ k a
  rw [AlgHom.convMul_apply, ← r.eq, map_sum, map_sum]
  have e := congrArg s.ofConv (l.sum_smul r)
  simpa only [map_sum, map_smul, map_one, Algebra.TensorProduct.lift_tmul, constantPoint,
    ofConv_toConv, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, extendForm_left,
    h _, mul_smul_comm, mul_one] using e

theorem mul_right (h : PreservesForm f p) (rgt : f.IsRightInvariantIntegral)
    (s : WithConv (A →ₐ[k] R)) : PreservesForm f (p * constantPoint s) := by
  intro a
  let r := ℛ k a
  rw [AlgHom.convMul_apply, ← r.eq, map_sum, map_sum]
  have e := congrArg s.ofConv (rgt.sum_smul r)
  have right (z : R ⊗[k] A) (b : R) :
      extendForm R f (z * (b ⊗ₜ[k] 1)) = b * extendForm R f z := by
    rw [mul_comm, extendForm_left]
  simpa only [map_sum, map_smul, map_one, Algebra.TensorProduct.lift_tmul, constantPoint,
    ofConv_toConv, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, right,
    h _, mul_smul_comm, mul_one] using e

end PreservesForm

end

end Surfaces.Eff
