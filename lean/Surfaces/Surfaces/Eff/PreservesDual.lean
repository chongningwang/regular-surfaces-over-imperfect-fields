/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TranslateIntegral

/-! # Change of finite coordinates preserving a dual generator

The test is made on the coordinate ring for every affine base, and is
independent of any group structure. On group schemes it applies to
conjugation by every section, including infinitesimal sections.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open WithConv
open scoped TensorProduct Coalgebra

variable {k A R : Type u} [Field k] [CommRing A] [CommRing R] [Algebra k R]

noncomputable section
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

abbrev SpecOver (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] :=
  (Spec (.of A)).asOver (Spec (.of k))

section

variable [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]

@[expose] def specMap (f : A →ₐ[k] R) : SpecOver k R ⟶ SpecOver k A :=
  (Spec.map (CommRingCat.ofHom f.toRingHom)).asOver _

theorem specMap_comp (f : A →ₐ[k] R) (g : R →ₐ[k] B) :
    specMap g ≫ specMap f = specMap (g.comp f) := by
  apply Over.OverMorphism.ext
  exact (Spec.map_comp (CommRingCat.ofHom f.toRingHom)
    (CommRingCat.ofHom g.toRingHom)).symm

/-- The coordinate change preserves the specified functional over every
affine test scheme. -/
@[expose] def PreservesDual {T : Over (Spec (.of k))} (f : A →ₗ[k] k)
    (r : ∀ {W}, (W ⟶ T) → (W ⟶ SpecOver k A) → (W ⟶ SpecOver k A)) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] (t : SpecOver k R ⟶ T),
    ∃ p : WithConv (A →ₐ[k] R ⊗[k] A), PreservesForm f p ∧
      r (specMap Algebra.TensorProduct.includeLeft ≫ t)
        (specMap Algebra.TensorProduct.includeRight) = specMap p.ofConv

end

variable [HopfAlgebra k A]

theorem specMap_point (g : WithConv (A →ₐ[k] R)) :
    specMap g.ofConv = Spec.mapMulEquiv g := by
  apply Over.OverMorphism.ext
  exact (TauCeti.CommHopfAlgCat.mapMulEquiv_left g).symm

theorem specMap_constantPoint (s : WithConv (A →ₐ[k] R)) :
    specMap (constantPoint s).ofConv =
      specMap Algebra.TensorProduct.includeLeft ≫ Spec.mapMulEquiv s := by
  rw [← specMap_point, specMap_comp]
  rfl

theorem BiIntegral.conjugation (I : BiIntegral k A) {T : Over (Spec (.of k))}
    (s : T ⟶ SpecOver k A) :
    PreservesDual I.form (fun t z ↦ (t ≫ s) * z * (t ≫ s)⁻¹) := by
  intro R _ _ t
  obtain ⟨g, hg⟩ := Spec.mapMulEquiv.surjective (t ≫ s)
  let u := toConv (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A)
  refine ⟨constantPoint g * u * constantPoint g⁻¹,
    ((PreservesForm.universal I.form).mul_left I.left g).mul_right I.right g⁻¹, ?_⟩
  dsimp only
  rw [specMap_point (constantPoint g * u * constantPoint g⁻¹), map_mul, map_mul,
    ← specMap_point (constantPoint g),
    ← specMap_point (constantPoint g⁻¹), specMap_constantPoint, specMap_constantPoint,
    map_inv, hg, GrpObj.comp_inv, Category.assoc, ← specMap_point u]

end

end Surfaces.Eff
