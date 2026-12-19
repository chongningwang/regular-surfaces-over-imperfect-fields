/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Resolution.Descent
public import Surfaces.Red.Frobenius.HeightOne
public import Mathlib.RingTheory.Norm.Transitivity

/-! # Norm and power maps on rational functions

The argument needs only integrality of regular functions above affine opens. In
particular it applies to generically finite proper maps even in the presence of
exceptional curves.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

noncomputable section
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsDominant f]

/-- A multiplicative map on rational functions sending sections to sections and
acting by the d-th power on rational functions from the base. -/
structure Transfer (d : ℕ) where
  map : Y.functionField →* X.functionField
  on_base : ∀ r, map (f.functionFieldMap r) = r ^ d
  regular : ∀ {U : X.Opens} [Nonempty U], IsAffineOpen U →
    ∀ a : Γ(Y, f ⁻¹ᵁ U), ∃ b : Γ(X, U),
      X.germToFunctionField U b = map (Y.germToFunctionField (f ⁻¹ᵁ U) a)

namespace Transfer

variable {f} {d : ℕ} (N : Transfer f d) {U : X.Opens} [Nonempty U]

theorem unit (aff : IsAffineOpen U) (a : Γ(Y, f ⁻¹ᵁ U)ˣ) :
    ∃ b : Γ(X, U)ˣ, X.germToFunctionField U b.val =
      N.map (Y.germToFunctionField (f ⁻¹ᵁ U) a.val) := by
  obtain ⟨b, hb⟩ := N.regular aff a.val
  obtain ⟨c, hc⟩ := N.regular aff a.inv
  have h : b * c = 1 := by
    apply X.germToFunctionField_injective U
    rw [map_mul, hb, hc, ← map_mul, ← map_mul, a.val_inv, map_one, map_one, map_one]
  exact ⟨⟨b, c, h, (mul_comm _ _).trans h⟩, hb⟩

variable (f) [UniversallyClosed f]

theorem integral (aff : IsAffineOpen U) (a : Γ(Y, f ⁻¹ᵁ U)) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := ((algebraMap X.functionField Y.functionField).comp
      (algebraMap Γ(X, U) X.functionField)).toAlgebra
    _root_.IsIntegral Γ(X, U) (Y.germToFunctionField (f ⁻¹ᵁ U) a) := by
  intro alg alg'
  obtain ⟨P, monic, root⟩ := f.isIntegral_app_of_universallyClosed aff a
  refine ⟨P, monic, ?_⟩
  change P.eval₂ (X.germToFunctionField U ≫ f.functionFieldMap).hom _ = 0
  rw [f.germToFunctionField_functionFieldMap]
  change P.eval₂ ((Y.germToFunctionField _).hom.comp (f.app U).hom) _ = 0
  rw [← Polynomial.hom_eval₂, root, map_zero]

variable [IsNormalScheme X]

/-- The generic degree is taken over the indicated inclusion of function fields. -/
def norm : let _ := f.functionFieldMap.hom.toAlgebra
    Transfer f (Module.finrank X.functionField Y.functionField) := by
  intro alg
  refine ⟨Algebra.norm X.functionField, fun r ↦ Algebra.norm_algebraMap r, ?_⟩
  intro U ne aff a
  let _ := ((algebraMap X.functionField Y.functionField).comp
    (algebraMap Γ(X, U) X.functionField)).toAlgebra
  have : IsScalarTower Γ(X, U) X.functionField Y.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have := functionField_isFractionRing_of_isAffineOpen X U aff
  have := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen aff
  exact IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_norm X.functionField (integral f aff a))

/-- A field-power containment gives descent by that power, independently of the
degree of the field extension. -/
def power (h : Frobenius.HeightOne d f.functionFieldMap.hom) : Transfer f d := by
  let g : Y.functionField → X.functionField := fun a ↦ (h a).choose
  have hg (a : Y.functionField) : f.functionFieldMap.hom (g a) = a ^ d := (h a).choose_spec
  have inj := f.functionFieldMap.hom.injective
  let N : Y.functionField →* X.functionField :=
    { toFun := g
      map_one' := inj (by rw [hg, one_pow, map_one])
      map_mul' := fun a b ↦ inj (by rw [hg, map_mul, hg, hg, mul_pow]) }
  refine ⟨N, fun r ↦ inj ((hg _).trans (map_pow f.functionFieldMap.hom r d).symm), ?_⟩
  intro U ne aff a
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := ((algebraMap X.functionField Y.functionField).comp
    (algebraMap Γ(X, U) X.functionField)).toAlgebra
  have : IsScalarTower Γ(X, U) X.functionField Y.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have := functionField_isFractionRing_of_isAffineOpen X U aff
  have := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen aff
  apply IsIntegrallyClosed.isIntegral_iff.mp
  apply (isIntegral_algebraMap_iff (B := Y.functionField)).mp
  change _root_.IsIntegral Γ(X, U) (f.functionFieldMap.hom (g _))
  rw [hg]
  exact (integral f aff a).pow d

end Transfer

end

end Surfaces.Eff
