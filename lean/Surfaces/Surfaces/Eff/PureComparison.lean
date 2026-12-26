/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.PureSections

/-! # Degree-zero Künneth by the external product of sections -/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry Scheme.Modules
open scoped TensorProduct CategoryTheory.MonObj

namespace Surfaces.Eff.ProductTrace

universe u

variable {k : Type u} [Field k]

private theorem onto {V W : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] (e : V ≃ₗ[k] W) (f : V →ₗ[k] W)
    (h : Function.Injective f) : Function.Surjective f := by
  have hi : Function.Injective (e.symm.toLinearMap.comp f) := e.symm.injective.comp h
  intro y
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hi (e.symm y)
  exact ⟨x, e.symm.injective hx⟩

@[expose] def onSections {X : Scheme.{u}} [X.Over (Spec (.of k))] {M N : X.Modules} (e : M ≅ N) :
    Γ(M, ⊤) ≃ₗ[k] Γ(N, ⊤) where
  toFun := e.hom.app ⊤
  invFun := e.inv.app ⊤
  left_inv x := by
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.hom_inv_id, Hom.id_app]
    rfl
  right_inv x := by
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.inv_hom_id, Hom.id_app]
    rfl
  map_add' := map_add _
  map_smul' r x := by
    rw [base_smul_globalSections, Hom.app_smul, RingHom.id_apply, base_smul_globalSections]

variable (A B : Over (Spec (.of k))) (P : InvertibleSheaf A.left) (Q : InvertibleSheaf B.left)

def exteriorObj :
    (pullback (fst A B).left).obj P.obj ⊗ (pullback (snd A B).left).obj Q.obj ≅
      (exterior A B P Q).obj :=
  (eqToIso (InvertibleSheaf.pullback_obj_obj (fst A B).left P).symm ⊗ᵢ
    eqToIso (InvertibleSheaf.pullback_obj_obj (snd A B).left Q).symm) ≪≫
      (InvertibleSheaf.tensorProductObjIso _ _).symm

@[expose] def pureSection (s : Γ(P.obj, ⊤)) (t : Γ(Q.obj, ⊤)) : Γ((exterior A B P Q).obj, ⊤) :=
  (exteriorObj A B P Q).hom.app ⊤
    (tmulRight ((pullback (fst A B).left).obj P.obj)
      ((snd A B).left.pullbackSections Q.obj ⊤ t) ((fst A B).left.pullbackSections P.obj ⊤ s))

variable [IsProper A.hom] [IsProper B.hom]
  [A.left.Over (Spec (.of k))] [B.left.Over (Spec (.of k))]
  [(A ⊗ B).left.Over (Spec (.of k))]
  (wa : A.left ↘ Spec (.of k) = A.hom) (wb : B.left ↘ Spec (.of k) = B.hom)
  (w : (A ⊗ B).left ↘ Spec (.of k) = (A ⊗ B).hom)
  [Module.Finite k (Cohomology P.obj 0)] [Module.Finite k (Cohomology Q.obj 0)]

/-- PD2 supplies equality of dimensions. The map itself is pullback and tensor product. -/
def pureComparison :
    Γ(P.obj, ⊤) ⊗[k] Γ(Q.obj, ⊤) ≃ₗ[k] Γ((exterior A B P Q).obj, ⊤) := by
  have hp : (fst A B).left ≫ A.left ↘ Spec (.of k) = (A ⊗ B).left ↘ Spec (.of k) := by
    rw [wa, w, Over.w]
  have hq : (snd A B).left ≫ B.left ↘ Spec (.of k) = (A ⊗ B).left ↘ Spec (.of k) := by
    rw [wb, w, Over.w]
  have := Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k A.left P.obj)
  have := Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k B.left Q.obj)
  let f := productMap _ _ hp hq P.obj Q.obj
  let e := onSections (k := k) (exteriorObj A B P Q)
  have h : Function.Injective f :=
    productMap_injective _ _ hp hq P.obj (IsPullback.of_hasPullback A.hom B.hom) wa Q
  exact (LinearEquiv.ofBijective f ⟨h, onto
    ((exteriorSections A B P Q wa wb w).trans e.symm) f h⟩).trans e

theorem pureComparison_tmul (s : Γ(P.obj, ⊤)) (t : Γ(Q.obj, ⊤)) :
    pureComparison A B P Q wa wb w (s ⊗ₜ[k] t) = pureSection A B P Q s t := by
  have hp : (fst A B).left ≫ A.left ↘ Spec (.of k) = (A ⊗ B).left ↘ Spec (.of k) := by
    rw [wa, w, Over.w]
  have hq : (snd A B).left ≫ B.left ↘ Spec (.of k) = (A ⊗ B).left ↘ Spec (.of k) := by
    rw [wb, w, Over.w]
  exact congrArg ((exteriorObj A B P Q).hom.app ⊤) (productMap_tmul _ _ hp hq P.obj Q.obj s t)

end Surfaces.Eff.ProductTrace
