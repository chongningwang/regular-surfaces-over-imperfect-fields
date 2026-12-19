/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Frobenius.Detection
public import TauCeti.AlgebraicGeometry.Geometrically.Reduced

/-! # The single-extension test on schemes in §2 of red -/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

namespace Surfaces.Red.Frobenius

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} [ExpChar k p]

/-- Identify reducedness on an affine chart after extending the ground field. -/
theorem affine_test (A : Type u) [CommRing A] [Algebra k A] :
    AlgebraicGeometry.IsReduced (pullback (Spec.algebraMap k A) (Spec.algebraMap k K)) ↔
      _root_.IsReduced (K ⊗[k] A) := by
  let e := pullbackSpecIso k A K
  let t := Algebra.TensorProduct.comm k K A
  constructor
  · intro h
    have : _root_.IsReduced (A ⊗[k] K) :=
      (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion e.inv)
    exact isReduced_of_injective t t.injective
  · intro h
    have : _root_.IsReduced (A ⊗[k] K) := isReduced_of_injective t.symm t.symm.injective
    exact isReduced_of_isOpenImmersion e.hom

/-- The criterion on a scheme. In particular, take K to be a copy of k with
structure map the p-th power map. -/
theorem geometricallyReduced_iff (hp : 1 < p)
    (roots : ∀ c : k, ∃ t : K, t ^ p = algebraMap k K c)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    GeometricallyReduced f ↔ IsReduced (pullback f (Spec.algebraMap k K)) := by
  constructor
  · intro h
    infer_instance
  intro h
  have onSpec (A : CommRingCat.{u}) (j : Spec A ⟶ X) [IsOpenImmersion j] :
      GeometricallyReduced (j ≫ f) := by
    let g := Spec.algebraMap k K
    have red : IsReduced (pullback (j ≫ f) g) :=
      isReduced_of_isOpenImmersion (pullback.map (j ≫ f) g f g j (𝟙 _) (𝟙 _)
        (Category.comp_id _) (by simp))
    obtain ⟨φ, eq⟩ := Spec.map_surjective (j ≫ f)
    algebraize [φ.hom]
    have e : Spec.algebraMap k A = j ≫ f := eq
    rw [← e] at red ⊢
    rw [AlgebraicGeometry.geometricallyReduced_iff,
      geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
    intro L _ _
    exact (affine_test (k := k) (K := L) A).mpr
      (reduced_extension hp roots ((affine_test (k := k) (K := K) A).mp red) L)
  rw [AlgebraicGeometry.geometricallyReduced_iff,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro L _ _
  let g := Spec.algebraMap k L
  refine @IsReduced.of_openCover _ (Scheme.Pullback.openCoverOfLeft X.affineCover f g)
    fun (i : X.affineCover.I₀) ↦ ?_
  have hSpec := onSpec _ ((X.affineCover.X i).isoSpec.inv ≫ X.affineCover.f i)
  rw [Category.assoc] at hSpec
  have : GeometricallyReduced (X.affineCover.f i ≫ f) :=
    (MorphismProperty.cancel_left_of_respectsIso @GeometricallyReduced
      (X.affineCover.X i).isoSpec.inv _).mp hSpec
  exact TauCeti.AlgebraicGeometry.isReduced_pullback_of_geometricallyReduced
    (X.affineCover.f i ≫ f) g

end Surfaces.Red.Frobenius
