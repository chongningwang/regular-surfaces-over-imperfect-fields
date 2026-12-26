/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MVProduct
public import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

/-! # Cancelling a base change in a tensor product -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


open scoped TensorProduct

theorem cancel_tensor {R A M N T : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [AddCommGroup T] [Module R T] [Module A T]
    [IsScalarTower R A T] (f : N →ₗ[R] T) (h : IsBaseChange A f) :
    ∃ e : M ⊗[R] N ≃+ M ⊗[A] T, ∀ x y, e (x ⊗ₜ[R] y) = x ⊗ₜ[A] f y := by
  let d := TensorProduct.AlgebraTensorModule.cancelBaseChange R A A M N
  refine ⟨(d.symm.trans (TensorProduct.congr (LinearEquiv.refl A M) h.equiv)).toAddEquiv, ?_⟩
  intro x y
  have eq : d.symm (x ⊗ₜ[R] y) = x ⊗ₜ[A] ((1 : A) ⊗ₜ[R] y) := by
    apply d.injective
    rw [LinearEquiv.apply_symm_apply]
    simp [d]
  have hh := congrArg (TensorProduct.congr (LinearEquiv.refl A M) h.equiv) eq
  rw [TensorProduct.congr_tmul, h.equiv_tmul, one_smul, LinearEquiv.refl_apply] at hh
  exact hh

variable {X Y Z : Scheme.{u}} (q : Z ⟶ Y) (F : Z.Modules) (N : Y.Modules)

/-- The second pullback contributes exactly the tensor factor over the chart ring. -/
theorem second_tensor [F.IsQuasicoherent] [N.IsQuasicoherent]
    {V : Y.Opens} {W : Z.Opens} (v : IsAffineOpen V) (w : IsAffineOpen W)
    (j : W ≤ q ⁻¹ᵁ V) :
    let _ : Algebra Γ(Y, V) Γ(Z, W) := (q.appLE V W j).hom.toAlgebra
    let _ : Module Γ(Y, V) Γ(F, W) := Module.compHom _ (algebraMap Γ(Y, V) Γ(Z, W))
    ∃ e : Γ(F, W) ⊗[Γ(Y, V)] Γ(N, V) ≃+ Γ(F ⊗ (pullback q).obj N, W),
      ∀ x y, e (x ⊗ₜ[Γ(Y, V)] y) = tmulRight F (q.pullbackSectionsLE N V W j y) x := by
  intro alg mod
  let T := (pullback q).obj N
  let : Module Γ(Y, V) Γ(T, W) := Module.compHom _ (algebraMap Γ(Y, V) Γ(Z, W))
  have : IsScalarTower Γ(Y, V) Γ(Z, W) Γ(T, W) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(Y, V) Γ(Z, W) Γ(F, W) := .of_algebraMap_smul fun _ _ ↦ rfl
  let f : Γ(N, V) →ₗ[Γ(Y, V)] Γ(T, W) :=
    { toFun := q.pullbackSectionsLE N V W j
      map_add' := map_add _
      map_smul' := (q.pullbackSectionsLE N V W j).map_smulₛₗ }
  have hf := q.isBaseChange_pullbackSectionsLE N v w j (fun _ ↦ rfl) f (fun _ ↦ rfl)
  obtain ⟨d, hd⟩ := cancel_tensor (M := Γ(F, W)) f hf
  let μ : Γ(F, W) ⊗[Γ(Z, W)] Γ(T, W) →ₗ[Γ(Z, W)] Γ(F ⊗ T, W) :=
    (Functor.LaxMonoidal.μ (sectionsFunctor W) F T).hom
  have hμ : Function.Bijective μ := bijective_μ_sectionsFunctor F T w
  refine ⟨d.trans (LinearEquiv.ofBijective μ hμ).toAddEquiv, fun x y ↦ ?_⟩
  rw [AddEquiv.trans_apply, hd, tmulRight_apply]
  rfl

end Surfaces.Eff.ProductTrace
