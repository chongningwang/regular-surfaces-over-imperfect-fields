/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Geometric
public import Surfaces.Red.Models.Bounds.SmallRank

/-! # Extending scalars by a single algebraic element

With normality and exact constants, the function field is linearly
disjoint from every simple algebraic extension.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits
open scoped TensorProduct

variable {F K : Type u} [Field F] [Field K] [Algebra F K] {C : Scheme.{u}}
  [C.Over (Spec (.of F))] [IsIntegral C]

theorem extend_reduced_iff : IsReduced (Extend F K C) ↔
    _root_.IsReduced (K ⊗[F] C.functionField) := by
  constructor
  · intro h
    obtain ⟨U, _, _, _, _, _, hw⟩ := exists_affineOpen_isFractionRing (k := F) (X := C)
    obtain ⟨j, _, _⟩ := exists_isOpenImmersion_tensorProduct_of_isPullback hw (Extend.square F K C)
    have : _root_.IsReduced (Γ(C, U) ⊗[F] K) :=
      (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion j)
    have : _root_.IsReduced (C.functionField ⊗[F] K) :=
      TauCeti.isReduced_tensorProduct_of_isLocalization (nonZeroDivisors Γ(C, U)) _ K
    let e := Algebra.TensorProduct.comm F K C.functionField
    exact isReduced_of_injective e e.injective
  intro h
  let f := C ↘ Spec (.of F)
  let g := Spec.algebraMap F K
  have loc (A : CommRingCat.{u}) (j : Spec A ⟶ C) [IsOpenImmersion j] :
      IsReduced (pullback (j ≫ f) g) := by
    obtain ⟨φ, eq⟩ := Spec.map_surjective (j ≫ f)
    algebraize [φ.hom]
    have e : Spec.algebraMap F A = j ≫ f := eq
    rw [← e]
    apply (Frobenius.affine_test (k := F) (K := K) A).mpr
    rcases subsingleton_or_nontrivial A with _ | _
    · infer_instance
    have : IsDomain A := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion j)
    let iso := j.functionFieldAlgEquivOfIsOpenImmersion e.symm (FractionRing A)
    let ψ := iso.symm.toAlgHom.comp (IsScalarTower.toAlgHom F A (FractionRing A))
    have inj : Function.Injective ψ := iso.symm.injective.comp (IsFractionRing.injective A _)
    exact isReduced_of_injective (Algebra.TensorProduct.map (AlgHom.id F K) ψ)
      (Module.Flat.lTensor_preserves_injective_linearMap _ inj)
  refine @IsReduced.of_openCover _ (Scheme.Pullback.openCoverOfLeft C.affineCover f g)
    fun (i : C.affineCover.I₀) ↦ ?_
  have : IsOpenImmersion (C.affineOpenCover.f i) :=
    inferInstanceAs (IsOpenImmersion (C.affineCover.f i))
  exact loc (C.affineOpenCover.X i) (C.affineOpenCover.f i)

theorem extend_irreducible (K : Type u) [Field K] [Algebra F K] [IsNormalScheme C]
    (c : Function.Bijective (Scheme.Modules.baseRingToGlobalSections F C)) :
    IrreducibleSpace (Extend F K C) := by
  have : GeometricallyIrreducible (C.fromSpecStalk (genericPoint C) ≫ (C ↘ Spec (.of F))) := by
    rw [Scheme.fromSpecStalk_genericPoint_comp_over]
    exact field_irreducible (exact_constants c)
  have h := GeometricallyIrreducible.of_comp_isDominant (C.fromSpecStalk (genericPoint C))
    (C ↘ Spec (.of F))
  exact pullback_of_geometrically h.geometrically_irreducibleSpace K _

private theorem reduced_domain (R : Type u) [CommRing R] [IsDomain R] :
    _root_.IsReduced R := inferInstance

theorem extend_integral_simple [IsNormalScheme C] [FiniteDimensional F K]
    (c : Function.Bijective (Scheme.Modules.baseRingToGlobalSections F C)) (b : PowerBasis F K) :
    IsIntegral (Extend F K C) := by
  let e : K →ₐ[F] AlgebraicClosure C.functionField := IsAlgClosed.lift
  have := (disjoint_simple (exact_constants c) e.fieldRange (b.map e.equivFieldRange)).isDomain
  have : IsDomain (K ⊗[F] C.functionField) := MulEquiv.isDomain _
    (Algebra.TensorProduct.congr e.equivFieldRange (AlgEquiv.refl : C.functionField ≃ₐ[F]
      C.functionField)).toMulEquiv
  have := extend_irreducible K c
  have : IsReduced (Extend F K C) := extend_reduced_iff.mpr (reduced_domain _)
  exact isIntegral_of_irreducibleSpace_of_isReduced _


omit [IsIntegral C] in
noncomputable def Extend.trans (L : Type u) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] :
    let _ := Extend.over F K C
    Extend K L (Extend F K C) ≅ Extend F L C := by
  have comm : Spec.algebraMap K L ≫ Spec.algebraMap F K = Spec.algebraMap F L := by
    simp only [Spec.algebraMap, ← Spec.map_comp]
    congr 1
    ext x
    exact (IsScalarTower.algebraMap_apply F K L x).symm
  exact pullbackLeftPullbackSndIso _ (Spec.algebraMap F K) _ ≪≫ pullback.congrHom rfl comm

end Surfaces.Eff
