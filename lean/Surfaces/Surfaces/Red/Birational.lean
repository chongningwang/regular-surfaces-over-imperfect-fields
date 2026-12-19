/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Constants
public import Surfaces.Red.Frobenius.Scheme
public import TauCeti.FieldTheory.Separable.GeometricallyReduced
public import TauCeti.RingTheory.TensorProduct.Reduced

/-! # Geometric reducedness and the function field -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]

theorem reduced_functionField (h : GeometricallyReduced (X ↘ Spec (.of k))) :
    Algebra.IsGeometricallyReduced k X.functionField := by
  rw [Algebra.isGeometricallyReduced_field_iff]
  let L := AlgebraicClosure k
  obtain ⟨U, _, _, _, _, _, hw⟩ := exists_affineOpen_isFractionRing (k := k) (X := X)
  obtain ⟨j, _, _⟩ := exists_isOpenImmersion_tensorProduct_of_isPullback hw
    (IsPullback.of_hasPullback (X ↘ Spec (.of k)) (Spec.algebraMap k L))
  have : _root_.IsReduced (Γ(X, U) ⊗[k] L) :=
    (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion j)
  have : _root_.IsReduced (X.functionField ⊗[k] L) :=
    TauCeti.isReduced_tensorProduct_of_isLocalization (nonZeroDivisors Γ(X, U)) _ L
  let e := Algebra.TensorProduct.comm k L X.functionField
  exact isReduced_of_injective e e.injective

/-- Pull reducedness back from the function field along an affine chart.
An empty chart has the zero ring and is handled separately. -/
theorem reduced_chart (h : Algebra.IsGeometricallyReduced k X.functionField)
    (A : CommRingCat.{u}) (j : Spec A ⟶ X) [IsOpenImmersion j] :
    GeometricallyReduced (j ≫ (X ↘ Spec (.of k))) := by
  obtain ⟨φ, eq⟩ := Spec.map_surjective (j ≫ (X ↘ Spec (.of k)))
  algebraize [φ.hom]
  have e : Spec.algebraMap k A = j ≫ (X ↘ Spec (.of k)) := eq
  rw [← e, geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro L _ _
  apply (Frobenius.affine_test (k := k) (K := L) A).mpr
  rcases subsingleton_or_nontrivial A with _ | _
  · infer_instance
  have : IsDomain A := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion j)
  let iso := j.functionFieldAlgEquivOfIsOpenImmersion e.symm (FractionRing A)
  let ψ := iso.symm.toAlgHom.comp (IsScalarTower.toAlgHom k A (FractionRing A))
  have inj : Function.Injective ψ := iso.symm.injective.comp (IsFractionRing.injective A _)
  have := TauCeti.isReduced_tensorProduct_of_isGeometricallyReduced
    (k := k) (K := X.functionField) L
  let t := Algebra.TensorProduct.comm k L X.functionField
  have : _root_.IsReduced (L ⊗[k] X.functionField) := isReduced_of_injective t t.injective
  exact isReduced_of_injective (Algebra.TensorProduct.map (AlgHom.id k L) ψ)
    (Module.Flat.lTensor_preserves_injective_linearMap _ inj)

theorem geometricallyReduced_iff_functionField :
    GeometricallyReduced (X ↘ Spec (.of k)) ↔
      Algebra.IsGeometricallyReduced k X.functionField := by
  refine ⟨reduced_functionField, fun h ↦ ?_⟩
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro L _ _
  let f := X ↘ Spec (.of k)
  let g := Spec.algebraMap k L
  refine @IsReduced.of_openCover _ (Scheme.Pullback.openCoverOfLeft X.affineCover f g)
    fun (i : X.affineCover.I₀) ↦ ?_
  have : IsOpenImmersion (X.affineOpenCover.f i) :=
    inferInstanceAs (IsOpenImmersion (X.affineCover.f i))
  have red := reduced_chart h (X.affineOpenCover.X i) (X.affineOpenCover.f i)
  exact isReduced_pullback_of_geometricallyReduced (X.affineOpenCover.f i ≫ f) g

/-- Descent along an inclusion of function fields, in particular a birational map. -/
theorem reduced_of_functionField_map {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsIntegral Y]
    (φ : X.functionField →ₐ[k] Y.functionField)
    (h : GeometricallyReduced (Y ↘ Spec (.of k))) :
    GeometricallyReduced (X ↘ Spec (.of k)) := by
  have := reduced_functionField h
  exact geometricallyReduced_iff_functionField.mpr
    (Algebra.IsGeometricallyReduced.of_injective φ φ.injective)

theorem reduced_birational {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsIntegral Y]
    (e : X.functionField ≃ₐ[k] Y.functionField) :
    GeometricallyReduced (X ↘ Spec (.of k)) ↔ GeometricallyReduced (Y ↘ Spec (.of k)) :=
  ⟨reduced_of_functionField_map e.symm.toAlgHom, reduced_of_functionField_map e.toAlgHom⟩

end Surfaces.Red
