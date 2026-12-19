/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.OpenSections

/-! # The Mayer–Vietoris boundary in an affine coordinate ring
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules Opposite CategoryTheory.Limits
open scoped MonoidalCategory

noncomputable section

variable {k A B : Type u} [Field k] [CommRing A] [CommRing B] {X : Scheme.{u}}
  {U V : X.Opens}

namespace OpenSections

variable (cover : U ⊔ V = ⊤) (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
  (e : j.opensRange = U ⊓ V)
  [X.Over (Spec (.of k))] [Algebra k A]
  (hj : j ≫ (X ↘ Spec (.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k A)))

include hj in
theorem restrict_scalar (r : k) (x : A) :
    (value j e).symm (r • x) = (baseRingToGlobalSections k X r) •
      (show Γ(𝟙_ X.Modules, U ⊓ V) from (value j e).symm x) := by
  rw [sectionsGlobal_smul, Algebra.smul_def, map_mul]
  have v : (value j e).symm (algebraMap k A r) = X.presheaf.map
      (homOfLE (le_top : U ⊓ V ≤ ⊤)).op (baseRingToGlobalSections k X r) := by
    apply (value j e).symm_apply_eq.mpr
    rw [value_top, chartValue_constant j hj]
  rw [v]
  rfl

/-- The connecting map on functions, linear over the ground field. -/
@[expose] def boundary (cover : U ⊔ V = ⊤)
    (hj : j ≫ (X ↘ Spec (.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    A →ₗ[k] Cohomology (𝟙_ X.Modules) 1 where
  toFun x := mayerVietorisBoundaryLinear (𝟙_ X.Modules) U V cover ((value j e).symm x)
  map_add' x y := by
    rw [map_add]
    exact map_add (mayerVietorisBoundaryLinear (𝟙_ X.Modules) U V cover) _ _
  map_smul' r x := by
    rw [RingHom.id_apply, restrict_scalar j e hj, base_smul_cohomology]
    exact _root_.map_smul (mayerVietorisBoundaryLinear (𝟙_ X.Modules) U V cover) _ _

theorem surjective (u : IsAffineOpen U) (v : IsAffineOpen V) :
    Function.Surjective (boundary j e cover hj) := by
  exact (mayerVietorisBoundaryLinear_surjective (𝟙_ X.Modules) U V cover
    (subsingleton_cohomologyOn_succ_of_isAffineOpen _ u 0)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen _ v 0)).comp (value j e).symm.surjective

theorem criterion (x : A) :
    boundary j e cover hj x = 0 ↔ ∃ a : Γ(X, U), ∃ b : Γ(X, V),
      value j e (X.presheaf.map (homOfLE inf_le_left).op a -
        X.presheaf.map (homOfLE inf_le_right).op b) = x := by
  change mayerVietorisBoundaryLinear (𝟙_ X.Modules) U V cover ((value j e).symm x) = 0 ↔ _
  refine Iff.trans (LinearMap.mem_ker (f := mayerVietorisBoundaryLinear
    (𝟙_ X.Modules) U V cover) (y := (value j e).symm x)).symm ?_
  rw [ker_mayerVietorisBoundaryLinear]
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    refine ⟨a, b, (value j e).eq_symm_apply.mp ?_⟩
    erw [mayerVietorisSectionsDifferenceLinear_apply, mayerVietorisSectionsDifference_apply] at h
    exact h
  · rintro ⟨a, b, h⟩
    refine ⟨(a, b), ?_⟩
    erw [mayerVietorisSectionsDifferenceLinear_apply, mayerVietorisSectionsDifference_apply]
    exact (value j e).eq_symm_apply.mpr h

end OpenSections

end

end Surfaces.Eff
