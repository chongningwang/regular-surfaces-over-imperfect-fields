/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Trace pairings under tensor product over a field -/

public noncomputable section

open scoped TensorProduct
namespace Surfaces.Eff.ProductTrace

universe u

variable {k : Type u} [Field k]
  {A B C P Q R : Type u}
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] [AddCommGroup P] [Module k P]
  [AddCommGroup Q] [Module k Q] [AddCommGroup R] [Module k R]

def tensorTrace (t : Module.Dual k A) (s : Module.Dual k B)
    (e : A ⊗[k] B ≃ₗ[k] C) : Module.Dual k C :=
  e.symm.dualMap (TensorProduct.dualDistrib k A B (t ⊗ₜ[k] s))

theorem tensorTrace_apply (t : Module.Dual k A) (s : Module.Dual k B)
    (e : A ⊗[k] B ≃ₗ[k] C) (a : A) (b : B) :
    tensorTrace t s e (e (a ⊗ₜ[k] b)) = t a * s b := by
  rw [tensorTrace, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply,
    TensorProduct.dualDistrib_apply]

/-- A square of pairings may be checked on pure tensors in both variables. -/
theorem perfect_tensor [FiniteDimensional k A] [FiniteDimensional k B]
    (f : P →ₗ[k] Module.Dual k A) (g : Q →ₗ[k] Module.Dual k B)
    (h : R →ₗ[k] Module.Dual k C)
    (hf : Function.Bijective f) (hg : Function.Bijective g)
    (e : A ⊗[k] B ≃ₗ[k] C) (i : P ⊗[k] Q ≃ₗ[k] R)
    (eq : ∀ p q a b, h (i (p ⊗ₜ[k] q)) (e (a ⊗ₜ[k] b)) = f p a * g q b) :
    Function.Bijective h := by
  let d := TensorProduct.congr (LinearEquiv.ofBijective f hf) (LinearEquiv.ofBijective g hg)
  let j := d.trans (TensorProduct.dualDistribEquiv k A B)
  have comm : e.dualMap.toLinearMap.comp (h.comp i.toLinearMap) = j.toLinearMap := by
    ext p q a b
    change h (i (p ⊗ₜ[k] q)) (e (a ⊗ₜ[k] b)) = _
    rw [eq]
    exact mul_comm _ _
  have bij := (Function.Bijective.of_comp_iff' e.dualMap.bijective (h ∘ i)).mp
    (show Function.Bijective (e.dualMap ∘ (h ∘ i)) from
      (show Function.Bijective (e.dualMap.toLinearMap.comp (h.comp i.toLinearMap)) by
        rw [comm]
        exact j.bijective))
  exact (Function.Bijective.of_comp_iff _ i.bijective).mp bij

end Surfaces.Eff.ProductTrace
