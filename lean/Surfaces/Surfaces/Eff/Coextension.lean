/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.Flat.Localization
public import TauCeti.LinearAlgebra.TensorProduct.Hom
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange

/-! # Base change for finite duality on affine charts

The comparison is defined for any algebra. Its source carries the extension
of the coextension action, and its target carries coextension over the new base.
Use local instances for these actions to avoid conflicts with pointwise scalars.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace Surfaces.Eff.Coextension

universe u

variable {A B S M : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [CommRing S] [Algebra A S] [AddCommGroup M] [Module A M]

/-- The underlying scalar extension of the Hom comparison. -/
def compare (A B S M : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [CommRing S] [Algebra A S] [AddCommGroup M] [Module A M] :
    S ⊗[A] (B →ₗ[A] M) →ₗ[S] (S ⊗[A] B →ₗ[S] S ⊗[A] M) :=
  (LinearMap.baseChangeHom A S B M).liftBaseChange S

theorem compare_tmul (s : S) (φ : B →ₗ[A] M) :
    compare A B S M (s ⊗ₜ φ) = s • φ.baseChange S := rfl

theorem compare_apply (s t : S) (φ : B →ₗ[A] M) (b : B) :
    compare A B S M (s ⊗ₜ φ) (t ⊗ₜ b) = (s * t) ⊗ₜ[A] φ b := by
  rw [compare_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul,
    TensorProduct.smul_tmul', smul_eq_mul]

/-- The action used in Mathlib's right adjoint to restriction of scalars. -/
abbrev action (A B M : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] : Module B (B →ₗ[A] M) where
  smul b φ := φ.comp (LinearMap.mulRight A b)
  one_smul φ := LinearMap.ext fun x ↦ congrArg φ (mul_one x)
  mul_smul b c φ := LinearMap.ext fun x ↦ congrArg φ (mul_assoc x b c).symm
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul b c φ := LinearMap.ext fun x ↦
    (congrArg φ (mul_add x b c)).trans (map_add φ _ _)
  zero_smul φ := LinearMap.ext fun x ↦ (congrArg φ (mul_zero x)).trans (map_zero φ)

attribute [local instance low] action

theorem action_apply (b : B) (φ : B →ₗ[A] M) (x : B) : (b • φ) x = φ (x * b) := rfl

local instance tower : IsScalarTower A B (B →ₗ[A] M) where
  smul_assoc a b φ := by
    ext x
    rw [action_apply, LinearMap.smul_apply, action_apply, mul_smul_comm, map_smul]

attribute [local instance low] TauCeti.CentralBaseChange.module

/-- Linearity for the full algebra over the new base. -/
theorem compare_smul (r : S ⊗[A] B) (z : S ⊗[A] (B →ₗ[A] M)) :
    compare A B S M (r • z) = r • compare A B S M z := by
  induction r using TensorProduct.inductionOn with
  | add r t hr ht => rw [add_smul, map_add, hr, ht, add_smul]
  | tmul s b =>
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [smul_add, map_add, hz, hw, map_add, smul_add]
    | tmul t φ =>
      apply LinearMap.ext
      intro x
      rw [TauCeti.CentralBaseChange.tmul_smul_tmul]
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul v c =>
        rw [action_apply, Algebra.TensorProduct.tmul_mul_tmul, compare_apply, compare_apply,
          action_apply, mul_assoc, mul_left_comm s, mul_comm s v]

/-- The canonical map as a linear map over the whole tensor product algebra. -/
def linearComparison :
    S ⊗[A] (B →ₗ[A] M) →ₗ[S ⊗[A] B] (S ⊗[A] B →ₗ[S] S ⊗[A] M) where
  toFun := compare A B S M
  map_add' := map_add _
  map_smul' := compare_smul

/-- The two base change hypotheses give the same canonical linear equivalence. -/
def equiv (h : IsBaseChange S (LinearMap.baseChangeHom A S B M)) :
    S ⊗[A] (B →ₗ[A] M) ≃ₗ[S ⊗[A] B] (S ⊗[A] B →ₗ[S] S ⊗[A] M) :=
  LinearEquiv.ofBijective linearComparison (by
    have eq : ⇑(compare A B S M) = ⇑h.equiv := by
      funext z
      induction z using TensorProduct.inductionOn with
      | tmul s φ => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    change Function.Bijective (compare A B S M)
    rw [eq]
    exact h.equiv.bijective)

theorem equiv_apply (h : IsBaseChange S (LinearMap.baseChangeHom A S B M))
    (z : S ⊗[A] (B →ₗ[A] M)) : equiv h z = compare A B S M z := rfl

variable (A B S M)

/-- Finite locally free source, arbitrary scalar extension. -/
def projective [Module.Finite A B] [Module.Projective A B] :=
  equiv (LinearMap.isBaseChange_baseChangeHom A S B M)

/-- Finitely presented source, flat scalar extension. -/
def flat [Module.FinitePresentation A B] [Module.Flat A S] :=
  equiv (Module.FinitePresentation.isBaseChange_map A B M S)

/-- Localization at any submonoid, including restriction to a principal open. -/
def localization [Module.FinitePresentation A B] (p : Submonoid A) [IsLocalization p S] :=
  letI := IsLocalization.flat S p
  flat A B S M

variable {A B S M}

@[simp] theorem projective_apply [Module.Finite A B] [Module.Projective A B]
    (z : S ⊗[A] (B →ₗ[A] M)) : projective A B S M z = compare A B S M z := rfl

@[simp] theorem flat_apply [Module.FinitePresentation A B] [Module.Flat A S]
    (z : S ⊗[A] (B →ₗ[A] M)) : flat A B S M z = compare A B S M z := rfl

@[simp] theorem localization_apply [Module.FinitePresentation A B]
    (p : Submonoid A) [IsLocalization p S] (z : S ⊗[A] (B →ₗ[A] M)) :
    localization A B S M p z = compare A B S M z := rfl

end Surfaces.Eff.Coextension
