/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MVProduct

/-! # Base-field linearity of the double boundary -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


open scoped TensorProduct

namespace PairCover

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
  (p : Z ⟶ X) (q : Z ⟶ Y)
  (hp : p ≫ X ↘ Spec (.of k) = Z ↘ Spec (.of k))
  (hq : q ≫ Y ↘ Spec (.of k) = Z ↘ Spec (.of k))
  (M : X.Modules) (N : Y.Modules) (C : PairCover X) (D : PairCover Y)

include hp in
theorem pull_smul (r : k) (s : Γ(M, C.both)) :
    C.pull p M (X.presheaf.map C.both.leTop.op (baseRingToGlobalSections k X r) • s) =
      Z.presheaf.map (C.pre p).both.leTop.op (baseRingToGlobalSections k Z r) • C.pull p M s := by
  have eq : p.appTop (baseRingToGlobalSections k X r) = baseRingToGlobalSections k Z r := by
    rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply, ← hp,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have h := ConcreteCategory.congr_hom (p.naturality C.both.leTop.op)
    (baseRingToGlobalSections k X r)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [← eq]
  exact ((p.pullbackSections M C.both).map_smulₛₗ _ _).trans
    (congrArg (fun a : Γ(Z, p ⁻¹ᵁ C.both) ↦ a • p.pullbackSections M C.both s) h)

variable [M.IsQuasicoherent] [N.IsQuasicoherent] (c : C.Affine) (d : D.Affine)

omit [Y.Over (Spec (.of k))] in
include hp in
theorem product_smul_left (r : k) (x : Cohomology M 1) (y : Cohomology N 1) :
    C.product p q M N D c d (r • x) y = r • C.product p q M N D c d x y := by
  obtain ⟨s, rfl⟩ := C.first_surjective M c x
  obtain ⟨t, rfl⟩ := D.first_surjective N d y
  rw [base_smul_cohomology, ← first_smul, product_first, product_first, cocycle_apply,
    cocycle_apply, pull_smul p hp, base_smul_cohomology]
  exact (C.pre p).classes_left _ _ (D.pre q) _ _ _

omit [X.Over (Spec (.of k))] in
include hq in
theorem product_smul_right (r : k) (x : Cohomology M 1) (y : Cohomology N 1) :
    C.product p q M N D c d x (r • y) = r • C.product p q M N D c d x y := by
  obtain ⟨s, rfl⟩ := C.first_surjective M c x
  obtain ⟨t, rfl⟩ := D.first_surjective N d y
  rw [base_smul_cohomology, ← first_smul, product_first, product_first, cocycle_apply,
    cocycle_apply, pull_smul q hq, base_smul_cohomology]
  exact (C.pre p).classes_right _ _ (D.pre q) _ _ _

def linearProduct : Cohomology M 1 ⊗[k] Cohomology N 1 →ₗ[k] Cohomology (coeff p q M N) 2 :=
  TensorProduct.lift
    { toFun := fun x ↦
        { toFun := C.product p q M N D c d x
          map_add' := map_add _
          map_smul' := fun r y ↦ C.product_smul_right p q hq M N D c d r x y }
      map_add' := fun x y ↦ by
        ext z
        exact DFunLike.congr_fun (map_add (C.product p q M N D c d) x y) z
      map_smul' := fun r x ↦ by
        ext y
        exact C.product_smul_left p q hp M N D c d r x y }

theorem linearProduct_first (s : Γ(M, C.both)) (t : Γ(N, D.both)) :
    C.linearProduct p q hp hq M N D c d (C.first M s ⊗ₜ[k] D.first N t) =
      C.cocycle p q M N D s t := by
  rw [linearProduct, TensorProduct.lift.tmul]
  exact C.product_first p q M N D c d s t

end PairCover
end Surfaces.Eff.ProductTrace
