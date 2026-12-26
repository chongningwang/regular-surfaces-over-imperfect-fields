/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Coextension

/-! # Functoriality and coherence of the coextension comparison -/

@[expose] public noncomputable section

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

namespace Surfaces.Eff.Coextension

universe u

variable {A B S M N : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [CommRing S] [Algebra A S] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Postcomposition in the coefficient module commutes with base change. -/
theorem natural (g : M →ₗ[A] N) (z : S ⊗[A] (B →ₗ[A] M)) :
    compare A B S N ((LinearMap.llcomp A B M N g).baseChange S z) =
      (g.baseChange S).comp (compare A B S M z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, LinearMap.comp_add]
  | tmul s φ =>
    rw [LinearMap.baseChange_tmul, compare_tmul, compare_tmul]
    change s • (g.comp φ).baseChange S = _
    rw [LinearMap.baseChange_comp, LinearMap.comp_smul]

/-- The adjunction counit, evaluation at one. -/
def counit (A B M : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] : (B →ₗ[A] M) →ₗ[A] M :=
  LinearMap.applyₗ (1 : B)

/-- The square of counits commutes on the entire extended module. -/
theorem counit_compare (z : S ⊗[A] (B →ₗ[A] M)) :
    counit S (S ⊗[A] B) (S ⊗[A] M) (compare A B S M z) =
      (counit A B M).baseChange S z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul s φ =>
    change compare A B S M (s ⊗ₜ φ) (1 ⊗ₜ (1 : B)) = _
    rw [compare_apply, mul_one, LinearMap.baseChange_tmul]
    rfl

/-- Identity base change after the standard unit identifications. -/
theorem identity (z : A ⊗[A] (B →ₗ[A] M)) (x : A ⊗[A] B) :
    TensorProduct.lid A M (compare A B A M z x) =
      TensorProduct.lid A (B →ₗ[A] M) z (TensorProduct.lid A B x) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | tmul s φ =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t b =>
      rw [compare_apply, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
        TensorProduct.lid_tmul, LinearMap.smul_apply, map_smul, mul_smul]

variable {T : Type u} [CommRing T] [Algebra A T] [Algebra S T] [IsScalarTower A S T]

/-- Comparing twice agrees with comparing directly along the composite.
Both the functional and its argument may be arbitrary tensors. -/
theorem trans (z : T ⊗[S] (S ⊗[A] (B →ₗ[A] M))) (x : T ⊗[S] (S ⊗[A] B)) :
    cancelBaseChange A S T T M
      (compare S (S ⊗[A] B) T (S ⊗[A] M) ((compare A B S M).baseChange T z) x) =
    compare A B T M (cancelBaseChange A S T T _ z) (cancelBaseChange A S T T _ x) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | tmul t y =>
    induction y using TensorProduct.inductionOn with
    | add y v hy hv => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hy, hv]
    | tmul s φ =>
      rw [LinearMap.baseChange_tmul, compare_tmul, compare_tmul, cancelBaseChange_tmul,
        compare_tmul, LinearMap.baseChange_smul, LinearMap.baseChange_baseChange]
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul,
        smul_assoc]
      rw [← IsScalarTower.algebraMap_smul T s, map_smul, LinearEquiv.apply_symm_apply,
        IsScalarTower.algebraMap_smul, smul_comm t s]

section Adjunction

open ModuleCat

attribute [local instance low] action

/-- The concrete Hom module with its precomposition action is Mathlib's
coextension. The linearity proofs account for the two A-module structures on B. -/
def moduleCatEquiv (A B M : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] :
    (B →ₗ[A] M) ≃ₗ[B] (coextendScalars (algebraMap A B)).obj (ModuleCat.of A M) where
  toFun φ := (CoextendScalars.equiv _ _).symm
    { toFun := fun b ↦ φ b
      map_add' := fun x y ↦ φ.map_add x y
      map_smul' := fun a b ↦ by
        change φ (algebraMap A B a * (show B from b)) = a • φ b
        rw [← Algebra.smul_def, map_smul] }
  invFun ψ :=
    { toFun := fun b ↦ ψ b
      map_add' := fun x y ↦ (CoextendScalars.equiv _ _ ψ).map_add x y
      map_smul' := fun a b ↦ by
        rw [Algebra.smul_def]
        exact (CoextendScalars.equiv _ _ ψ).map_smul a b }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two descriptions of evaluation at one coincide. -/
theorem moduleCat_counit (φ : B →ₗ[A] M) :
    ((restrictCoextendScalarsAdj (algebraMap A B)).counit.app (ModuleCat.of A M))
      (moduleCatEquiv A B M φ) = counit A B M φ := rfl

/-- Postcomposition also agrees with the categorical functor on morphisms. -/
theorem moduleCat_natural (g : M →ₗ[A] N) (φ : B →ₗ[A] M) :
    (coextendScalars (algebraMap A B)).map (ModuleCat.ofHom g) (moduleCatEquiv A B M φ) =
      moduleCatEquiv A B N (g.comp φ) := rfl

end Adjunction

end Surfaces.Eff.Coextension
