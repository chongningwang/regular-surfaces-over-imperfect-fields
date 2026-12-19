/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PrimeFiber

/-! # Spaces of rational sections

We use the realization in the function field both to test independence
over the base and to compute the dimension by cohomology.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open SchemeWeilDivisor Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [X.Over (Spec (.of k))] (D : SchemeWeilDivisor X)

section

variable [∀ t : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (t : X))]

noncomputable def sectionInclusion : Γ(D.sheaf, ⊤) →ₗ[k] X.functionField :=
  (Scheme.globalRationalFunctionsEquivFunctionField (k := k) (X := X)).toLinearMap ∘ₗ
    { toFun := (sheafι D).app ⊤
      map_add' := map_add _
      map_smul' c s := by
        rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.Hom.app_smul,
          Scheme.Modules.base_smul_globalSections, RingHom.id_apply] }

theorem sectionInclusion_injective : Function.Injective (sectionInclusion k D) :=
  (Scheme.globalRationalFunctionsEquivFunctionField (k := k) (X := X)).injective.comp
    (sheafι_app_injective D ⊤)

theorem sectionInclusion_range (z : X.functionField) :
    z ∈ LinearMap.range (sectionInclusion k D) ↔ InSystem D z := by
  have : Nonempty (⊤ : X.Opens) := ⟨genericPoint X, trivial⟩
  have ht : (Scheme.rationalFunctionsEquiv ⊤).symm z ∈ sections D ⊤ ↔ InSystem D z := by
    rw [mem_sections_iff, LinearEquiv.apply_symm_apply]
    simp only [InSystem, TopologicalSpace.Opens.mem_top, forall_const, WeilDivisor.coeff]
    by_cases h : z = 0
    · simp [h]
    simp only [h, false_or, ne_eq, not_false_eq_true, forall_const]
    exact forall_congr' fun i ↦ by omega
  rw [LinearMap.mem_range, ← ht, ← SetLike.mem_coe, ← range_sheafι_app D ⊤, Set.mem_range]
  refine exists_congr fun s ↦ ?_
  simp only [sectionInclusion, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.coe_coe, Scheme.globalRationalFunctionsEquivFunctionField_apply,
    LinearEquiv.eq_symm_apply]

end

variable [IsNormalScheme X]

noncomputable def systemSpace : Submodule k X.functionField :=
  let _ : ∀ i : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (i : X)) :=
    fun i ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  LinearMap.range (sectionInclusion k D)

theorem mem_systemSpace {z : X.functionField} :
    z ∈ systemSpace k D ↔ InSystem D z := by
  let _ : ∀ i : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (i : X)) :=
    fun i ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  exact sectionInclusion_range k D z

theorem systemSpace_equiv
    [∀ t : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (t : X))] :
    Nonempty (Cohomology D.sheaf 0 ≃ₗ[k] systemSpace k D) :=
  ⟨(cohomologyZeroBaseLinearEquiv k X D.sheaf).trans
    (LinearEquiv.ofInjective _ (sectionInclusion_injective k D))⟩

open Scheme.CartierDivisor

variable {k}

theorem surface_system_equiv (h : RegularSurface k X) (L : InvertibleSheaf X)
    (e : mk L = h.line D) : Nonempty (Cohomology L.obj 0 ≃ₗ[k] systemSpace k D) := by
  let _ : ∀ t : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (t : X)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨Q, eq, rep⟩ := cartier_line h D
  obtain ⟨iso⟩ := toLineBundleClass_eq_mk_iff.mp (rep.trans e.symm)
  let a := cohomologyBaseLinearEquivOfIso k (iso.symm ≪≫ Canonical.Normal.sheafIsoToWeilDivisor Q) 0
  subst D
  obtain ⟨b⟩ := systemSpace_equiv k Q.toWeilDivisor
  exact ⟨a.trans b⟩

theorem surface_system_finite (h : RegularSurface k X) : Module.Finite k (systemSpace k D) := by
  obtain ⟨L, e⟩ := mk_surjective (h.line D)
  obtain ⟨a⟩ := surface_system_equiv D h L e
  have := h.cohomologyBounds.finite L 0 (by decide)
  exact Module.Finite.equiv a

theorem curve_system_finite {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
    [IsNoetherian X] [IsNormalScheme X] (D : SchemeWeilDivisor X) :
    Module.Finite k (systemSpace k D) := by
  let _ : ∀ t : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (t : X)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨a⟩ := systemSpace_equiv k D
  have := finiteDimensional_cohomology_zero_sheaf k (Scheme.IsCurveOver.coheight_le_one (k := k)) D
  exact Module.Finite.equiv a

end Surfaces.Eff
