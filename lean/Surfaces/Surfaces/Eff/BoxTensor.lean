/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-! # Interchanging the middle factors of tensor products of sections -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


open scoped TensorProduct

variable {X : Scheme.{u}} {M N P Q : X.Modules} {U : X.Opens}

theorem tensor_app (f : M ⟶ P) (g : N ⟶ Q) (x : Γ(M, U)) (y : Γ(N, U)) :
    (f ⊗ₘ g).app U (tmulRight M y x) = tmulRight P (g.app U y) (f.app U x) := by
  have h := congrArg (fun φ ↦ φ.hom (x ⊗ₜ y))
    (Functor.LaxMonoidal.μ_natural (sectionsFunctor U) f g)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [tmulRight_apply, tmulRight_apply]
  exact h.symm

private theorem map_tensor {R : Type u} [CommRing R] {A B C D : ModuleCat.{u} R}
    (f : A ⟶ B) (g : C ⟶ D) (x : A) (y : C) :
    (f ⊗ₘ g).hom (x ⊗ₜ[R] y) = f.hom x ⊗ₜ[R] g.hom y :=
  ModuleCat.MonoidalCategory.tensorHom_tmul f g x y

set_option maxRecDepth 4096 in
theorem swap_app (x : Γ(M, U)) (y : Γ(N, U)) (s : Γ(P, U)) (t : Γ(Q, U)) :
    (tensorμ M N P Q).app U (tmulRight (M ⊗ N) (tmulRight P t s) (tmulRight M y x)) =
      tmulRight (M ⊗ P) (tmulRight N t y) (tmulRight M s x) := by
  have h := congrArg (fun φ ↦ φ.hom ((x ⊗ₜ y) ⊗ₜ (s ⊗ₜ t)))
    (tensorμ_comp_μ_tensorHom_μ_comp_μ (sectionsFunctor U) M N P Q)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  have swap : (tensorμ ((sectionsFunctor U).obj M) ((sectionsFunctor U).obj N)
      ((sectionsFunctor U).obj P) ((sectionsFunctor U).obj Q)).hom
      ((x ⊗ₜ[Γ(X, U)] y) ⊗ₜ[Γ(X, U)] (s ⊗ₜ[Γ(X, U)] t)) =
      ((x ⊗ₜ[Γ(X, U)] s) ⊗ₜ[Γ(X, U)] (y ⊗ₜ[Γ(X, U)] t)) :=
    ModuleCat.MonoidalCategory.tensorμ_apply (A := (sectionsFunctor U).obj M)
      (B := (sectionsFunctor U).obj N) (C := (sectionsFunctor U).obj P)
      (D := (sectionsFunctor U).obj Q) x y s t
  erw [swap, map_tensor, map_tensor] at h
  rw [tmulRight_apply (M ⊗ N) (L := P ⊗ Q), tmulRight_apply (M ⊗ P) (L := N ⊗ Q)]
  simp only [tmulRight_apply]
  exact h.symm

theorem app_res (f : M ⟶ N) {V : X.Opens} (i : U ⟶ V) (x : Γ(M, V)) :
    f.app U (M.presheaf.map i.op x) = N.presheaf.map i.op (f.app V x) :=
  PresheafOfModules.naturality_apply f.val i.op x

theorem app_inv (e : M ≅ N) (x : Γ(M, U)) :
    e.inv.app U (e.hom.app U x) = x := by
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.hom_inv_id, Hom.id_app]
  rfl

end Surfaces.Eff.ProductTrace
